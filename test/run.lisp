;;;; run.lisp
;;;; Builds the seeded VLM kernel and runs the tests of EigenLisp Core on it.
;;;;
;;;; Copyright (c) 2026 The EigenLisp Contributors. MIT License.
;;;;
;;;; Usage: sbcl --script test/run.lisp, from the root of this repository. The
;;;; repositories metamachine and virtual-lisp-machine are found in the
;;;; directories named by the environment variables EIGL_METAMACHINE and
;;;; EIGL_VLM, or beside this repository. When the environment variable
;;;; EIGL_VLM_OS is "windows", the kernel is built for Windows and run under
;;;; Wine: the command in the environment variable EIGL_WINE, or wine. The exit
;;;; status is 0 when every test passes. When the environment variable
;;;; EIGL_NATIVE_INPUTS names a directory, the kernel and the inputs that boot
;;;; and test Core on the host of the kernel are also written there. When the
;;;; environment variable EIGL_CODE is "bytecode", Core is built and runs with
;;;; bytecode only, its own functions included, as on hosts without native code.

(require "asdf")

(defun sibling-directory (variable name)
  "Return the directory named by the environment variable VARIABLE, or the
directory NAME beside the current directory."
  (let ((value (uiop:getenv variable)))
    (if (and value (plusp (length value)))
        (uiop:ensure-directory-pathname value)
        (merge-pathnames (make-pathname :directory (list :relative :up name))
                         (uiop:getcwd)))))

(push (sibling-directory "EIGL_METAMACHINE" "metamachine") asdf:*central-registry*)
(push (sibling-directory "EIGL_VLM" "virtual-lisp-machine") asdf:*central-registry*)
(asdf:load-system "eigl-vlm")

(defvar *os*
  (if (string-equal (or (uiop:getenv "EIGL_VLM_OS") "") "windows") :windows :linux)
  "The operating system the kernel is built for.")

(defvar *native-code*
  (not (string-equal (or (uiop:getenv "EIGL_CODE") "") "bytecode"))
  "True when Core is given native code, false when it runs bytecode only.")

(defun runner ()
  "The command that runs the kernel: Wine for Windows, or none."
  (if (eq *os* :windows) (list (or (uiop:getenv "EIGL_WINE") "wine")) '()))

(defun host-path (pathname)
  "PATHNAME as the kernel names it: under Wine, on the drive Z:, which is the
root of the file system."
  (if (eq *os* :windows)
      (concatenate 'string "Z:" (namestring pathname))
      (namestring pathname)))

(defvar *build-directory*
  (uiop:ensure-directory-pathname (merge-pathnames "build/" (uiop:getcwd)))
  "The directory of the kernel and the instruction table.")

(defun file-octets (pathname)
  "Return the contents of the file PATHNAME as a vector of octets."
  (with-open-file (stream pathname :element-type '(unsigned-byte 8))
    (let ((octets (make-array (file-length stream) :element-type '(unsigned-byte 8))))
      (read-sequence octets stream)
      octets)))

(defun program-octets (&rest parts)
  "Return the octets of PARTS in order: each a pathname of a file, or a string
of text, followed by a newline."
  (apply #'concatenate '(vector (unsigned-byte 8))
         (mapcan (lambda (part)
                   (list (if (pathnamep part)
                             (file-octets part)
                             (map '(vector (unsigned-byte 8)) #'char-code part))
                         (vector 10)))
                 parts)))

(defun run-kernel (kernel arguments octets)
  "Run KERNEL with the command-line ARGUMENTS and OCTETS as its standard input.
Return its output, error output and exit status."
  (uiop:with-temporary-file (:stream stream :pathname pathname
                             :element-type '(unsigned-byte 8))
    (write-sequence octets stream)
    (finish-output stream)
    (uiop:run-program (append (runner) (cons (namestring kernel) arguments))
                      :input pathname :output :string :error-output :string
                      :ignore-error-status t)))

(defun run-test (name kernel arguments &rest parts)
  "Run the program of PARTS on KERNEL with the command-line ARGUMENTS, print
its output, and return true when its exit status is 0."
  (format t "~&~A~%" name)
  (multiple-value-bind (output error status)
      (run-kernel kernel arguments (apply #'program-octets parts))
    (format t "~A" output)
    (unless (zerop status)
      (format t "~A~&exit status ~D~%" error status))
    (zerop status)))

(defun run-repl-test (kernel image)
  "Run a session of the REPL from IMAGE on KERNEL, and return true when its
output shows the values and the report of an error it expects."
  (format t "~&REPL session, from the image~%")
  (multiple-value-bind (output error status)
      (run-kernel kernel (list image)
                  (program-octets "(+ 1 2)" "(values 1 :two \"three\")" "(car 5)" "(list * **)"))
    (let ((passed (and (zerop status)
                       (search (format nil "* 3~%") output)
                       (search (format nil "* 1~%:TWO~%\"three\"~%") output)
                       (search "Error: The value 5 is not of type LIST." error)
                       (search "[USE-VALUE]" error)
                       (search (format nil "* (1 3)~%") output))))
      (format t "~:[failed~%~A~A~;passed~%~]" passed output error)
      passed)))

(defun source-file (name)
  "Return the pathname of the file NAME of this repository."
  (merge-pathnames name (uiop:getcwd)))

(defparameter *core-files*
  (list "src/02-macros.lisp" "src/03-numbers.lisp" "src/04-sequences.lisp" "src/05-packages.lisp"
        "src/06-reader.lisp" "src/07-printer.lisp" "src/08-clos.lisp" "src/09-conditions.lisp"
        "src/10-repl.lisp" "src/11-system.lisp" "src/12-streams.lisp" "src/13-files.lisp"
        "src/14-loop.lisp" "src/15-compile-file.lisp" "src/16-irrational.lisp" "src/17-random.lisp"
        "src/18-sequences.lisp" "src/19-types.lisp" "src/20-numbers.lisp" "src/21-places.lisp" "src/22-streams.lisp" "src/23-printer.lisp" "src/24-documentation.lisp" "src/25-pretty.lisp" "src/26-format.lisp" "src/27-restarts.lisp" "src/28-environment.lisp" "src/29-objects.lisp" "src/30-pathnames.lisp" "src/31-native.lisp"
        "src/99-image.lisp")
  "The source files of Core proper, in the order of the boot.")

(defun native-table ()
  "The pathname of the native code of the instructions, written by MAIN."
  (merge-pathnames "vlm-native.lisp" *build-directory*))

(defun core-boot-parts (table)
  "Return the parts of the input of the kernel that boot Core, as boot.lisp
describes, with the instruction table TABLE, the native code of the
instructions before 99-image.lisp, and a form that gives Core's own code
native code; with bytecode only, a form that turns native code off before
99-image.lisp. The input that follows is read and compiled by Core."
  (let ((bootstrap (source-file "src/00-bootstrap.lisp"))
        (compiler (source-file "src/01-compiler.lisp")))
    (append (list bootstrap table compiler (source-file "src/boot.lisp")
                  "(%compile-forms)" bootstrap compiler ":end-of-source"
                  "(%compile-forms)")
            (mapcar #'source-file (butlast *core-files*))
            (if *native-code*
                (list (native-table) (source-file (car (last *core-files*)))
                      ;; Core's own code is given native code before the image is saved.
                      "(%nativize-image)")
                (list "(setq *%native-code* nil)" (source-file (car (last *core-files*))))))))

(defun write-native-inputs (directory kernel table)
  "Write to DIRECTORY what a host of the kernel needs to boot Core and run its
tests without SBCL: the kernel, boot-input.lisp, which saves core.image in the
current directory, core-tests.lisp and repl-input.lisp, the session of
RUN-REPL-TEST."
  (let ((directory (uiop:ensure-directory-pathname directory)))
    (ensure-directories-exist directory)
    (flet ((write-octets (name octets)
             (with-open-file (stream (merge-pathnames name directory) :direction :output
                                     :element-type '(unsigned-byte 8) :if-exists :supersede)
               (write-sequence octets stream))))
      (write-octets (file-namestring kernel) (file-octets kernel))
      (write-octets "boot-input.lisp"
                    (apply #'program-octets
                           (append (core-boot-parts table)
                                   (list "(%halt (if (save-image \"core.image\" #'%repl) 0 1))"))))
      (write-octets "core-tests.lisp" (file-octets (source-file "test/core-tests.lisp")))
      (write-octets "repl-input.lisp" (program-octets "(+ 1 2)" "(values 1 :two \"three\")" "(car 5)"
                                                      "(list * **)")))))

(defun main ()
  "Build the kernel, run the tests and exit with their status."
  (ensure-directories-exist *build-directory*)
  (let ((kernel (eigl-vlm:build-seeded-vlm *build-directory* :os *os*))
        (table (merge-pathnames "vlm-instructions.lisp" *build-directory*)))
    (eigl-vlm:write-instruction-table table)
    (eigl-vlm:write-native-table (native-table) :os *os*)
    (let ((native (uiop:getenv "EIGL_NATIVE_INPUTS")))
      (when (and native (plusp (length native))) (write-native-inputs native kernel table)))
    (let* ((bootstrap (source-file "src/00-bootstrap.lisp"))
           (compiler (source-file "src/01-compiler.lisp"))
           (image (host-path (merge-pathnames "core.image" *build-directory*)))
           (results
             (list (run-test "Compiler tests" kernel '() bootstrap table compiler
                             (source-file "test/compiler-tests.lisp"))
                   (run-test "Self-compilation" kernel '() bootstrap table compiler
                             (source-file "test/self-compile-1.lisp")
                             bootstrap compiler ":end-of-source"
                             (source-file "test/self-compile-2.lisp"))
                   ;; The boot of Core from source, which saves the image.
                   (apply #'run-test "Boot of Core" kernel '()
                          (append (core-boot-parts table)
                                  (list (format nil "(%halt (if (save-image ~S #'%repl) 0 1))"
                                                image))))
                   (run-test "Core tests, from the image" kernel (list image)
                             (source-file "test/core-tests.lisp"))
                   (run-repl-test kernel image))))
      (uiop:quit (if (every #'identity results) 0 1)))))

(main)
