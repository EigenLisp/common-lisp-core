;;;; 36-system-interface.lisp
;;;; The system interface of EigenLisp, exported from the package EIGENLISP:
;;;; the environment of the process, files and directories by their native
;;;; names, programs run as processes, and the standard streams of the
;;;; process. UIOP calls it, as it calls the extensions of other
;;;; implementations.
;;;;
;;;; Copyright (c) 2026 The EigenLisp Contributors. MIT License.

(in-package :eigenlisp-system)

;;; The environment

(defvar *%environment-table* nil
  "The environment of the process once a variable has been set: a list of
(NAME . VALUE), in the order of the environment, or NIL while it is that of
the host. The kernel has no C library, and its environment is the block with
which it was started, so a variable set by (SETF GETENV) is kept here, and is
passed to every program that RUN-PROGRAM runs.")

(defun %environment-alist ()
  "The environment of the process, as a list of (NAME . VALUE)."
  (or *%environment-table*
      (mapcar (lambda (entry)
                (let ((equals (position #\= entry :start (min 1 (length entry)))))
                  (if equals
                      (cons (subseq entry 0 equals) (subseq entry (+ equals 1)))
                      (cons entry ""))))
              (%environment))))

(defun %current-environment ()
  "The environment of the process, as a list of strings NAME=VALUE, as
RUN-PROGRAM passes it to a program."
  (if *%environment-table*
      (mapcar (lambda (pair) (concatenate 'string (car pair) "=" (cdr pair))) *%environment-table*)
      (%environment)))

(defun getenv (name)
  "The value of the environment variable NAME, a string, or NIL when it is not
set. On Windows, where the names of variables are not case-sensitive, NAME
matches regardless of case."
  (let ((test (if (%host-windows-p) #'string-equal #'string=)))
    (cdr (assoc name (%environment-alist) :test test))))

(defun (setf getenv) (value name)
  "Sets the environment variable NAME to the string VALUE, or unsets it when
VALUE is NIL, for this process and the programs that RUN-PROGRAM runs. Returns
VALUE."
  (let* ((test (if (%host-windows-p) #'string-equal #'string=))
         (table (remove name (%environment-alist) :key #'car :test test)))
    (setq *%environment-table*
          (if value (append table (list (cons name (string value)))) table))
    value))

(defun command-line-arguments ()
  "The arguments of the command line of the process, as strings, the name by
which the kernel was run first."
  (%command-line))

;;; Files and directories

(defun native-namestring (pathname)
  "The name by which the operating system knows the file of PATHNAME, a
pathname designator, which is translated if it is a logical pathname, but not
merged."
  (namestring (translate-logical-pathname (pathname pathname))))

(defun parse-native-namestring (string &key as-directory)
  "The pathname of the file that the operating system names by STRING. When
AS-DIRECTORY is true, the pathname is that of a directory, whose name and type
are NIL. On Windows, a backslash separates directories as a slash does.
Pathnames of Core treat the characters * and ? of a name as wild, so a native
name that contains them gives a wild pathname."
  (let ((string (if (%host-windows-p) (substitute #\/ #\\ string) string)))
    (parse-namestring (if (and as-directory (plusp (length string))
                               (char/= (char string (- (length string) 1)) #\/))
                          (concatenate 'string string "/")
                          string))))

(defun file-kind (pathname)
  "The kind of the file of PATHNAME: :FILE, :DIRECTORY, :SPECIAL for any other
kind, or NIL when there is no such file. A symbolic link is followed."
  (let ((status (%file-status (native-namestring (merge-pathnames pathname)))))
    (and status (if (eq (car status) :other) :special (car status)))))

(defun delete-directory (pathname)
  "Deletes the empty directory of PATHNAME, and returns T. Signals an error of
type OPERATING-SYSTEM-ERROR when it cannot be deleted."
  (let ((name (string-right-trim "/" (native-namestring (merge-pathnames pathname)))))
    (%check-system-result (%os-remove-directory (%string-octets name))
                          (format nil "Deleting the directory ~S" name))
    t))

(defun current-directory ()
  "The current directory of the process, as a pathname of a directory."
  (parse-native-namestring (%current-directory) :as-directory t))

(defun (setf current-directory) (pathname)
  "Makes the directory of PATHNAME the current directory of the process, and
returns it. *DEFAULT-PATHNAME-DEFAULTS* is not changed."
  (%change-directory (native-namestring (merge-pathnames pathname)))
  (current-directory))

;;; Processes

(defstruct (process (:constructor %make-process (pid input output error)) (:copier nil) (:predicate processp))
  "A program run by RUN-PROGRAM."
  (pid nil :read-only t)
  (input nil :read-only t)
  (output nil :read-only t)
  (error nil :read-only t)
  (%exit-code nil))

(setf (documentation 'process-pid 'function)
      "The identifier of the process: the identifier of the operating system on
Linux, and the handle of the process on Windows.")
(setf (documentation 'process-input 'function)
      "The stream to which the standard input of the process is written, when
RUN-PROGRAM was given :INPUT :STREAM, and otherwise NIL.")
(setf (documentation 'process-output 'function)
      "The stream from which the standard output of the process is read, when
RUN-PROGRAM was given :OUTPUT :STREAM, and otherwise NIL.")
(setf (documentation 'process-error 'function)
      "The stream from which the standard error output of the process is read,
when RUN-PROGRAM was given :ERROR :STREAM, and otherwise NIL.")

(defmethod print-object ((process process) stream)
  "Writes PROCESS unreadably, with its identifier and its exit code once it
has ended."
  (print-unreadable-object (process stream :type t)
    (format stream "~D~@[ exited ~D~]" (process-pid process) (process-%exit-code process))))

(defun process-exit-code (process)
  "The exit code of PROCESS if it has ended, and otherwise NIL, without
waiting. A process ended by a signal on Linux has the code 128 plus the number
of the signal."
  (or (process-%exit-code process)
      (let ((code (%poll-process (process-pid process))))
        (when code (setf (process-%exit-code process) code))
        code)))

(defun process-alive-p (process)
  "True while PROCESS has not ended."
  (null (process-exit-code process)))

(defun process-wait (process)
  "Waits for PROCESS to end, and returns its exit code."
  (or (process-%exit-code process)
      (setf (process-%exit-code process) (%wait-process (process-pid process)))))

(defun process-kill (process &optional (signal 15))
  "Sends the signal SIGNAL, a number, by default 15, SIGTERM, to PROCESS, unless
it has ended; on Windows, which has no signals, ends it with the exit code 128
plus SIGNAL. Returns PROCESS."
  (unless (process-exit-code process)
    (%kill-process (process-pid process) signal))
  process)

(defun %stream-descriptor (stream)
  "The descriptor of the file or socket of STREAM, or NIL when it has none."
  (and (typep stream 'stream) (eq (%structure-ref stream 0) :fd) (%structure-ref stream 1)))

(defun run-program (program arguments &key input output error directory
                                           (environment (%current-environment)) (wait t))
  "Runs the program PROGRAM, a string, found through the variable PATH when it
names no directory, with ARGUMENTS, a list of strings, and returns a PROCESS.

INPUT, OUTPUT and ERROR give its standard input, output and error output: NIL
for the null device, T for that of this process, :STREAM for a pipe, whose
end in this process is the stream PROCESS-INPUT, PROCESS-OUTPUT or
PROCESS-ERROR, or a stream on a file or a socket, which the program uses
directly; ERROR may also be :OUTPUT, for the same destination as the output.

DIRECTORY, when given, is the current directory of the program. ENVIRONMENT is
a list of strings NAME=VALUE, by default the environment of this process. When
WAIT is true, the default, RUN-PROGRAM returns when the program has ended."
  (let ((closed nil) (input-stream nil) (output-stream nil) (error-stream nil) null)
    (flet ((null-descriptor ()
             (or null (setq null (%open-file-descriptor (%null-device) (logior +open-read+ +open-write+)))))
           (descriptor-for (designator direction)
             (cond ((null designator) nil)
                   ((eq designator t) -1)
                   ((eq designator :stream)
                    (multiple-value-bind (read-end write-end) (%pipe)
                      (ecase direction
                        (:input (push read-end closed)
                         (setq input-stream (%make-stream :fd :descriptor write-end :direction :output))
                         read-end)
                        (:output (push write-end closed)
                         (%make-stream :fd :descriptor read-end)))))
                   ((%stream-descriptor designator))
                   (t (error "~S is not NIL, T, :STREAM or a stream on a file or a socket." designator)))))
      (let* ((input-descriptor (or (descriptor-for input :input) (null-descriptor)))
             (output-value (descriptor-for output :output))
             (output-descriptor (cond ((streamp output-value)
                                       (setq output-stream output-value) (first closed))
                                      (output-value)
                                      (t (null-descriptor))))
             (error-descriptor (if (eq error :output)
                                   output-descriptor
                                   (let ((value (descriptor-for error :output)))
                                     (cond ((streamp value) (setq error-stream value) (first closed))
                                           (value)
                                           (t (null-descriptor))))))
             (pid (let ((previous (and directory (%current-directory))))
                    (when directory (setf (current-directory) directory))
                    (unwind-protect
                         (%spawn program arguments
                                 :input (if (eql input-descriptor -1) nil input-descriptor)
                                 :output (if (eql output-descriptor -1) nil output-descriptor)
                                 :error (if (eql error-descriptor -1) nil error-descriptor)
                                 :environment environment)
                      (when previous (%change-directory previous))
                      (dolist (descriptor closed) (%close-file-descriptor descriptor))
                      (when null (%close-file-descriptor null)))))
             (process (%make-process pid input-stream output-stream error-stream)))
        (when wait (process-wait process))
        process))))

;;; The standard streams of the process

(defvar *stdin* *standard-input*
  "The stream of the standard input of the process, which *STANDARD-INPUT*
designates at the start.")
(defvar *stdout* *standard-output*
  "The stream of the standard output of the process, which *STANDARD-OUTPUT*
designates at the start.")
(defvar *stderr* *error-output*
  "The stream of the standard error output of the process, which *ERROR-OUTPUT*
designates at the start.")
