;;;; 13-files.lisp
;;;; Pathnames, files, LOAD, processes and sockets.
;;;;
;;;; Copyright (c) 2026 The EigenLisp Contributors. MIT License.
;;;;
;;;; Pathnames follow the file system of the host. The host is NIL. On Linux the
;;;; device is NIL; on Windows it is the letter of the drive, as a string, and
;;;; a backslash separates components as a slash does, a namestring being
;;;; written with slashes. The
;;;; directory is a list beginning with :ABSOLUTE or :RELATIVE, a name and a
;;;; type are separated by the last dot of the file name (a name that begins
;;;; with its only dot has no type), and the version is :NEWEST. The wildcards
;;;; * and ** parse as :WILD and :WILD-INFERIORS, and .. as :UP. Logical
;;;; pathnames are defined in 30-pathnames.lisp.

(defun %make-pathname-object (host device directory name type version)
  (let ((pathname (%make-structure 'pathname 6)))
    (%structure-set pathname 0 host)
    (%structure-set pathname 1 device)
    (%structure-set pathname 2 directory)
    (%structure-set pathname 3 name)
    (%structure-set pathname 4 type)
    (%structure-set pathname 5 version)
    pathname))
(defun pathnamep (object) (eq (%structure-type object) 'pathname))
(defun pathname-host (pathname &key case) (%structure-ref (pathname pathname) 0))
(defun pathname-device (pathname &key case) (%structure-ref (pathname pathname) 1))
(defun pathname-directory (pathname &key case) (%structure-ref (pathname pathname) 2))
(defun pathname-name (pathname &key case) (%structure-ref (pathname pathname) 3))
(defun pathname-type (pathname &key case) (%structure-ref (pathname pathname) 4))
(defun pathname-version (pathname) (%structure-ref (pathname pathname) 5))

(defun %wild-component (string)
  (cond ((string= string "*") :wild)
        ((string= string "**") :wild-inferiors)
        ((string= string "..") :up)
        (t string)))

;;; The letter of the drive that begins STRING, a path of Windows, or NIL.
(defun %drive-of (string)
  (and (>= (length string) 2) (alpha-char-p (char string 0)) (char= (char string 1) #\:)
       (string (char string 0))))

(defun parse-namestring (thing &optional host default-pathname &key (start 0) end junk-allowed)
  "The pathname that THING denotes, and the index after it."
  (cond ((pathnamep thing) (values thing start))
        ((streamp thing) (values (pathname thing) start))
        (t (let* ((string (subseq thing start end))
                  (windows (%host-windows-p))
                  (string (if windows (substitute #\/ #\\ string) string))
                  (device (and windows (%drive-of string)))
                  (string (if device (subseq string 2) string))
                  (slash (position #\/ string :from-end t))
                  (directory-part (if slash (subseq string 0 (+ slash 1)) nil))
                  (file (if slash (subseq string (+ slash 1)) string))
                  (directory
                    (when directory-part
                      (let ((parts nil) (i 0))
                        (loop (let ((next (position #\/ directory-part :start i)))
                                (unless next (return))
                                (when (> next i) (push (%wild-component (subseq directory-part i next)) parts))
                                (setq i (+ next 1))))
                        (cons (if (char= (char directory-part 0) #\/) :absolute :relative)
                              (remove "." (nreverse parts) :test #'equal)))))
                  (dot (position #\. file :from-end t))
                  (name (cond ((string= file "") nil)
                              ((or (null dot) (= dot 0)) file)
                              (t (subseq file 0 dot))))
                  (type (if (and dot (> dot 0)) (subseq file (+ dot 1)) nil)))
             (values (%make-pathname-object nil device directory
                                            (and name (%wild-component name))
                                            (and type (%wild-component type))
                                            ;; A namestring gives no version; merging
                                            ;; supplies :NEWEST (CLHS, MERGE-PATHNAMES).
                                            nil)
                     (or end (length thing)))))))

(defun pathname (designator)
  "The pathname that DESIGNATOR, a pathname designator, denotes: a pathname, a
namestring, a file stream, or a synonym stream to a pathname designator."
  (cond ((pathnamep designator) designator)
        ((stringp designator) (values (parse-namestring designator)))
        ((typep designator 'synonym-stream) (pathname (symbol-value (synonym-stream-symbol designator))))
        ((and (typep designator 'file-stream) (%structure-ref designator 11))
         (pathname (%structure-ref designator 11)))
        (t (error 'type-error :datum designator :expected-type '(or pathname string file-stream)))))

(defun %component-string (component)
  (case component ((:wild) "*") ((:wild-inferiors) "**") ((:up :back) "..") (t component)))

(defun directory-namestring (pathname)
  (let ((directory (pathname-directory pathname)))
    (with-output-to-string (s)
      (when directory
        (when (eq (car directory) :absolute) (write-char #\/ s))
        (dolist (part (cdr directory)) (write-string (%component-string part) s) (write-char #\/ s))))))
(defun file-namestring (pathname)
  (let ((pathname (pathname pathname)))
    (concatenate 'string
                 (or (%component-string (pathname-name pathname)) "")
                 (if (pathname-type pathname)
                     (concatenate 'string "." (%component-string (pathname-type pathname)))
                     ""))))
;;; The namestring of the directory of PATHNAME with its device, a drive of
;;; Windows.
(defun %device-directory-namestring (pathname)
  (let ((pathname (pathname pathname)))
    (concatenate 'string
                 (if (stringp (pathname-device pathname)) (concatenate 'string (pathname-device pathname) ":") "")
                 (directory-namestring pathname))))
(defun namestring (pathname)
  (let ((pathname (pathname pathname)))
    (concatenate 'string (%device-directory-namestring pathname) (file-namestring pathname))))
(defun host-namestring (pathname) "")
(defun enough-namestring (pathname &optional (defaults *default-pathname-defaults*))
  (let ((name (namestring pathname)) (prefix (directory-namestring defaults)))
    (if (and (> (length prefix) 0) (>= (length name) (length prefix)) (string= prefix name :end2 (length prefix)))
        (subseq name (length prefix))
        name)))

(defvar *default-pathname-defaults*
  (parse-namestring (concatenate 'string (%current-directory) "/")))

(defun %reset-default-pathname-defaults ()
  "Makes *DEFAULT-PATHNAME-DEFAULTS* the current directory of the process: an
image started in another directory than the one it was saved in uses its own."
  (setq *default-pathname-defaults* (parse-namestring (concatenate 'string (%current-directory) "/"))))

(defun make-pathname (&key (host nil host-p) (device nil device-p) (directory nil directory-p)
                           (name nil name-p) (type nil type-p) (version nil version-p) defaults case)
  (let ((defaults (if defaults (pathname defaults) nil)))
    (flet ((pick (given value-p index) (if value-p given (and defaults (%structure-ref defaults index)))))
      (%make-pathname-object (pick host host-p 0) (pick device device-p 1)
                             (let ((directory (pick directory directory-p 2)))
                               (cond ((eq directory :wild) '(:absolute :wild-inferiors))
                                     ((stringp directory) (list :absolute directory))
                                     (t directory)))
                             (pick name name-p 3) (pick type type-p 4) (pick version version-p 5)))))

(defun merge-pathnames (pathname &optional (defaults *default-pathname-defaults*) (default-version :newest))
  "PATHNAME with its missing components taken from DEFAULTS."
  (let* ((pathname (pathname pathname))
         (defaults (pathname defaults))
         (directory (pathname-directory pathname))
         (default-directory (pathname-directory defaults)))
    (%make-pathname-object
     (or (pathname-host pathname) (pathname-host defaults))
     (or (pathname-device pathname) (pathname-device defaults))
     (cond ((null directory) default-directory)
           ((and (eq (car directory) :relative) default-directory)
            (%simplify-directory (append default-directory (cdr directory))))
           (t directory))
     (or (pathname-name pathname) (pathname-name defaults))
     (or (pathname-type pathname) (pathname-type defaults))
     ;; A version still missing after the defaults is DEFAULT-VERSION (CLHS,
     ;; MERGE-PATHNAMES).
     (or (pathname-version pathname)
         (if (pathname-name pathname) nil (pathname-version defaults))
         default-version))))

(defun %simplify-directory (directory)
  "DIRECTORY without the components :UP that follow a name."
  (let ((result nil))
    (dolist (part directory (nreverse result))
      (if (and (eq part :up) result (stringp (car result)))
          (pop result)
          (push part result)))))

(defun wild-pathname-p (pathname &optional field)
  (let ((pathname (pathname pathname)))
    (flet ((wild (x) (member x '(:wild :wild-inferiors))))
      (and (case field
             ((:name) (wild (pathname-name pathname)))
             ((:type) (wild (pathname-type pathname)))
             ((:directory) (some #'wild (pathname-directory pathname)))
             (t (or (wild (pathname-name pathname)) (wild (pathname-type pathname))
                    (some #'wild (pathname-directory pathname)))))
           t))))

(defun pathname-match-p (pathname wildcard)
  (let ((pathname (pathname pathname)) (wildcard (pathname wildcard)))
    (flet ((matches (value pattern) (or (null pattern) (eq pattern :wild) (equal value pattern))))
      (and (matches (pathname-name pathname) (pathname-name wildcard))
           (matches (pathname-type pathname) (pathname-type wildcard))
           (or (null (pathname-directory wildcard))
               (member :wild-inferiors (pathname-directory wildcard))
               (equal (pathname-directory pathname) (pathname-directory wildcard)))))))

;;; Printing and reading pathnames: #P"...".
(let ((previous *print-object-hook*))
  (setq *print-object-hook*
        (lambda (object stream)
          (cond ((pathnamep object)
                 ;; A pathname whose namestring does not read back as an equal
                 ;; pathname cannot be printed readably (CLHS 22.1.3.11).
                 (when (and *print-readably* (not (equal (pathname (namestring object)) object)))
                   (error 'print-not-readable :object object))
                 (if (or *print-escape* *print-readably*)
                     (progn (write-string "#P" stream) (%write-string-object (namestring object) stream))
                     (write-string (namestring object) stream))
                 t)
                (previous (funcall previous object stream))
                (t nil)))))
(%add-standard-dispatch #\P (lambda (argument) (pathname (%read-required))))

;;; Files

(defun %native-namestring (pathname)
  (namestring (merge-pathnames pathname)))

(defun %check-not-wild (pathname)
  "Signals a FILE-ERROR when PATHNAME is wild: the functions that name one file
accept no wild pathname (CLHS 19.2.2.3)."
  (when (and (not (streamp pathname)) (wild-pathname-p pathname))
    (error 'file-error :pathname pathname))
  pathname)

(defun probe-file (pathname)
  "The truename of the file PATHNAME, or NIL when there is none."
  (%check-not-wild pathname)
  (let* ((name (%native-namestring pathname))
         (status (%file-status name)))
    (cond ((null status) nil)
          ((and (eq (car status) :directory) (pathname-name (pathname name)))
           (pathname (concatenate 'string name "/")))
          (t (pathname name)))))
(defun truename (pathname)
  (or (probe-file pathname) (error 'file-error :pathname pathname)))
(defun file-write-date (pathname)
  "The universal time at which the file PATHNAME was last written, or NIL. The
VLM gives the time in nanoseconds from 1970-01-01."
  (%check-not-wild pathname)
  (let ((status (%file-status (%native-namestring pathname))))
    (and status (+ (floor (third status) 1000000000) 2208988800))))
(defun file-author (pathname)
  "The author of the file PATHNAME: NIL, as the VLM gives none."
  (%check-not-wild pathname)
  nil)
(defun delete-file (pathname) (%delete-file (%native-namestring pathname)) t)
(defun rename-file (file new-name)
  "Renames FILE to NEW-NAME, merged with FILE; returns the new name, the
truename of FILE before it was renamed, and the truename of the file after."
  (let ((new (merge-pathnames new-name file))
        (old (truename file)))
    (%check-not-wild new)
    (%rename-file (%native-namestring file) (%native-namestring new))
    (values new old (truename new))))
(defun ensure-directories-exist (pathname &key verbose)
  (when (wild-pathname-p pathname :directory) (error 'file-error :pathname pathname))
  (let* ((merged (merge-pathnames pathname))
         (directory (pathname-directory merged))
         (created nil)
         (path (if (stringp (pathname-device merged)) (concatenate 'string (pathname-device merged) ":") "")))
    (dolist (part (cdr directory))
      (setq path (concatenate 'string path "/" part))
      (unless (%file-status path) (%make-directory path) (setq created t)))
    (values pathname created)))
(defun user-homedir-pathname (&optional host)
  (pathname (concatenate 'string (or (%getenv "HOME") (%getenv "USERPROFILE") "/") "/")))

(defun %subdirectories (directory)
  "The names of the subdirectories of the directory namestring DIRECTORY."
  (remove-if-not (lambda (entry) (eq (car (%file-status (concatenate 'string directory entry))) :directory))
                 (ignore-errors (%directory-entries directory))))

(defun %expand-directories (prefix components)
  "The namestrings of the directories under the directory namestring PREFIX
that the directory COMPONENTS match: :WILD matches one level of
subdirectories, :WILD-INFERIORS any number, and :UP or :BACK the parent."
  (if (null components)
      (list prefix)
      (let ((component (car components)))
        (cond ((eq component :wild)
               (mapcan (lambda (name) (%expand-directories (concatenate 'string prefix name "/") (cdr components)))
                       (%subdirectories prefix)))
              ((eq component :wild-inferiors)
               (append (%expand-directories prefix (cdr components))
                       (mapcan (lambda (name) (%expand-directories (concatenate 'string prefix name "/") components))
                               (%subdirectories prefix))))
              ((member component '(:up :back)) (%expand-directories (concatenate 'string prefix "../") (cdr components)))
              (t (%expand-directories (concatenate 'string prefix component "/") (cdr components)))))))

(defun %check-directory-markers (pathname components)
  "Signals a FILE-ERROR when :ABSOLUTE or :WILD-INFERIORS is followed at once
by :UP or :BACK in COMPONENTS, the directory of PATHNAME (CLHS 19.2.2.4.3)."
  (do ((tail components (cdr tail)))
      ((null tail) components)
    (when (and (member (car tail) '(:absolute :wild-inferiors)) (member (cadr tail) '(:up :back)))
      (error 'file-error :pathname pathname))))

(defun directory (pathname &key)
  "The truenames of the files that match PATHNAME, whose directory, name and
type may be wild (CLHS, DIRECTORY)."
  (let* ((pattern (merge-pathnames pathname))
         (components (%check-directory-markers pattern (pathname-directory pattern)))
         (prefix (concatenate 'string
                              (if (stringp (pathname-device pattern)) (concatenate 'string (pathname-device pattern) ":") "")
                              (if (eq (car components) :absolute) "/" "")))
         (result nil))
    (if (not (wild-pathname-p pattern))
        (let ((found (probe-file pattern))) (if found (list found) nil))
        (dolist (directory (%expand-directories prefix (cdr components)) (nreverse result))
          (if (and (null (pathname-name pattern)) (null (pathname-type pattern)))
              (push (pathname directory) result)
              (dolist (entry (ignore-errors (%directory-entries directory)))
                (let ((candidate (pathname (concatenate 'string directory entry))))
                  (when (and (not (eq (car (%file-status (concatenate 'string directory entry))) :directory))
                             (pathname-match-p candidate (make-pathname :directory (pathname-directory candidate)
                                                                       :defaults pattern)))
                    (push candidate result)))))))))

(defun open (filespec &key (direction :input) (element-type 'character) (if-exists nil if-exists-p)
                           (if-does-not-exist nil if-does-not-exist-p) external-format)
  "A stream to the file FILESPEC, as the standard describes, or NIL."
  (let ((if-exists (if if-exists-p if-exists :supersede))
        (if-does-not-exist (cond (if-does-not-exist-p if-does-not-exist)
                                 ((eq direction :probe) nil)
                                 ((or (eq direction :input) (member if-exists '(:overwrite :append))) :error)
                                 (t :create))))
    (let ((stream (%open-file-stream (%native-namestring filespec) direction element-type if-exists if-does-not-exist)))
      (when stream (%structure-set stream 11 (merge-pathnames filespec)))
      stream)))

(defmacro with-open-file ((variable filespec &rest options) &body body)
  `(let ((,variable (open ,filespec ,@options)))
     ,@(%declarations-of body)
     (unwind-protect (progn ,@(body-forms body nil)) (when ,variable (close ,variable)))))

;;; LOAD

(defvar *load-pathname* nil)
(defvar *load-truename* nil)
(defvar *load-verbose* nil)
(defvar *load-print* nil)
(defvar *compile-file-pathname* nil)
(defvar *compile-file-truename* nil)
(defvar *compile-verbose* nil)
(defvar *compile-print* nil)

(defun load (filespec &key (verbose *load-verbose*) (print *load-print*) (if-does-not-exist t)
                           external-format)
  "Reads and evaluates the forms of the file FILESPEC, or of the stream; a
file that COMPILE-FILE wrote is loaded as compiled code. *READTABLE* and
*PACKAGE* are bound to their current values around the loading (CLHS LOAD)."
  (let ((*readtable* *readtable*) (*package* *package*))
    (%load filespec verbose print if-does-not-exist)))

(defun %load (filespec verbose print if-does-not-exist)
  "LOAD of FILESPEC, within the bindings that LOAD makes."
  (if (streamp filespec)
      (progn (when verbose (format t "~&; loading ~A~%" filespec))
             (%load-stream filespec print))
      (let* ((pathname (merge-pathnames filespec))
             (found (or (probe-file pathname)
                        (and (null (pathname-type pathname))
                             (probe-file (merge-pathnames (make-pathname :type "lisp") pathname))))))
        (cond ((null found)
               (if if-does-not-exist (error 'file-error :pathname pathname) nil))
              (t (when verbose (format t "~&; loading ~A~%" (namestring found)))
                 (let ((*load-pathname* pathname) (*load-truename* found))
                   ;; A file that COMPILE-FILE wrote is loaded as compiled code.
                   (if (and (fboundp '%fasl-file-p) (%fasl-file-p found))
                       (%load-fasl found print)
                       (with-open-file (stream found) (%load-stream stream print)))))))))

(defun %load-stream (stream print)
  (let ((*package* *package*) (eof (list :eof)))
    (loop (let ((form (read stream nil eof)))
            (when (eq form eof) (return t))
            (let ((values (multiple-value-list (eval form))))
              (when print (format t "~&~{~S~^ ~}~%" values)))))))

;;; Processes

(defun run-program (program arguments &key input (output nil) (error nil))
  "Runs PROGRAM, found through PATH, with ARGUMENTS, strings, and waits for it.
OUTPUT and ERROR are NIL to discard the stream, T to share this process's, or
:STRING to collect it; INPUT is NIL, T, or a string given to the program.
Returns the exit status, and the output and error output collected."
  (multiple-value-bind (output-read output-write) (if (eq output :string) (%pipe) (values nil nil))
    (multiple-value-bind (error-read error-write) (if (eq error :string) (%pipe) (values nil nil))
      (multiple-value-bind (input-read input-write) (if (stringp input) (%pipe) (values nil nil))
        (let* ((null (%open-file-descriptor (%null-device) (logior +open-read+ +open-write+)))
               (pid (%spawn program arguments
                            :input (cond (input-read input-read) ((eq input t) nil) (t null))
                            :output (cond (output-write output-write) ((eq output t) nil) (t null))
                            :error (cond (error-write error-write) ((eq error t) nil) (t null)))))
          (%close-file-descriptor null)
          (dolist (d (list output-write error-write input-read)) (when d (%close-file-descriptor d)))
          (when input-write
            (%write-all input-write (%string-octets input nil))
            (%close-file-descriptor input-write))
          (let ((output-string (and output-read (%drain-descriptor output-read)))
                (error-string (and error-read (%drain-descriptor error-read))))
            (values (%wait-process pid) output-string error-string)))))))

(defun %drain-descriptor (descriptor)
  (let ((stream (%make-stream :fd :descriptor descriptor)) (codes nil))
    (loop (let ((code (%stream-read-code stream)))
            (when (< code 0) (close stream) (return (map 'string #'code-char (nreverse codes))))
            (push code codes)))))

;;; Sockets

(defun socket-connect (host port)
  "A bidirectional stream of a TCP connection to HOST, a name or a dotted
address, at PORT."
  (%make-stream :fd :direction :io :descriptor (%socket-connect (%resolve-host host) port)))

(defun socket-listen (host port &key (backlog 16))
  "A descriptor of a TCP socket listening at HOST and PORT; port 0 chooses a
free port, which %SOCKET-LOCAL-PORT returns."
  (%socket-listen (%resolve-host host) port backlog))

(defun socket-accept (listener)
  "A bidirectional stream of the next connection to the socket LISTENER."
  (%make-stream :fd :direction :io :descriptor (%socket-accept listener)))
