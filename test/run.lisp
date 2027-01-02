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

(defvar *optimizing-compiler*
  (not (string-equal (or (uiop:getenv "EIGL_COMPILER") "") "current"))
  "True when Core is compiled again by the optimizing compiler before the image
is saved, and compiles by it; false, with EIGL_COMPILER set to current, when
it keeps the compiler of the boot, for comparison.")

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
its output, and return true when its exit status is 0 and it wrote nothing to
its error output, where the REPL reports an error in a top-level form even
when the forms after it run."
  (format t "~&~A~%" name)
  (multiple-value-bind (output error status)
      (run-kernel kernel arguments (apply #'program-octets parts))
    (format t "~A" output)
    (let ((passed (and (zerop status) (zerop (length error)))))
      (unless passed
        (format t "~A~&exit status ~D~@[, and output on the error output~]~%"
                error status (plusp (length error))))
      passed)))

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
        "src/18-sequences.lisp" "src/19-types.lisp" "src/20-numbers.lisp" "src/21-places.lisp" "src/22-streams.lisp" "src/23-printer.lisp" "src/24-documentation.lisp" "src/25-pretty.lisp" "src/26-format.lisp" "src/27-restarts.lisp" "src/28-environment.lisp" "src/29-objects.lisp" "src/30-pathnames.lisp" "src/31-native.lisp" "src/32-ssa.lisp" "src/33-ssa-translate.lisp" "src/34-ssa-optimize.lisp" "src/35-ssa-bytecode.lisp" "src/36-system-interface.lisp" "src/37-native-lowering.lisp"
        "src/99-image.lisp")
  "The source files of Core proper, in the order of the boot.")

(defun native-table ()
  "The pathname of the native code of the instructions, written by MAIN."
  (merge-pathnames "vlm-native.lisp" *build-directory*))

(defun lowered-actions ()
  "The pathname of the lowering of the actions of the instructions into machine
operations, for the native back end, written by MAIN."
  (merge-pathnames "vlm-lowered-actions.lisp" *build-directory*))

(defun run-banner-test (kernel image)
  "Starts the REPL from IMAGE on KERNEL without arguments, with --nologo and
with --noinform, and returns true when each prints the parts of the banner
that it should: the art and the lines after it, only the lines, and nothing."
  (format t "~&Banner and its flags, from the image~%")
  (flet ((parts (arguments)
           (let ((output (run-kernel kernel (cons image arguments) (program-octets "(+ 1 2)"))))
             (list (and (search "\\_\\ /_/\\_\\" output) t)
                   (and (search ": Common Lisp for Scientific Computing" output) t)
                   (and (search "Copyright (c)" output) t)
                   (and (search (format nil "* 3~%") output) t)))))
    (let* ((cases (list (list '() '(t t t t))
                        (list '("--nologo") '(nil t t t))
                        (list '("--noinform") '(nil nil nil t))))
           (failures (loop for (arguments expected) in cases
                           for found = (parts arguments)
                           unless (equal found expected)
                             collect (list arguments found expected))))
      (format t "~:[failed: ~{~S~^, ~}~%~;passed~%~]" (null failures) failures)
      (null failures))))

(defun run-optimizing-self-compilation-test (kernel image)
  "Compiles the functions of the boot again, from IMAGE on KERNEL, by the
optimizing compiler that the boot compiled by itself, and returns true when
the code is the same as the boot's: the optimizing compiler is at a fixed
point. With EIGL_COMPILER set to current, there is nothing to compare."
  (format t "~&Self-compilation by the optimizing compiler, from the image~%")
  (if (not *optimizing-compiler*)
      (progn (format t "skipped: EIGL_COMPILER is current~%") t)
      (let* ((output (run-kernel kernel (list image "--noinform")
                                 (program-octets "(in-package :eigenlisp-system)"
                                                 "(format t \"~&differ: ~S~%\" (%self-compilation-differences))")))
             (passed (search "differ: NIL" output)))
        (format t "~:[failed: ~A~%~;passed~%~]" passed
                (subseq output (or (search "differ:" output) 0)))
        passed)))

(defun %symbol-name-in-cl (name)
  "The name of NAME when it is a symbol of the package COMMON-LISP, or NIL."
  (and (symbolp name)
       (nth-value 1 (find-symbol (symbol-name name) "COMMON-LISP"))
       (symbol-name name)))

(defun %body-documentation (body)
  "The documentation string at the head of BODY, after its declarations, or NIL."
  (loop for (item . rest) on body
        do (cond ((and (consp item) (symbolp (car item)) (string= (symbol-name (car item)) "DECLARE")))
                 ((and (stringp item) rest) (return item))
                 (t (return nil)))))

(defun %option-documentation (options)
  "The documentation string of the option :DOCUMENTATION among OPTIONS, or NIL."
  (second (find-if (lambda (option) (and (consp option) (eq (car option) :documentation))) options)))

(defun note-documented-definition (form table)
  "Records in TABLE, under the name and documentation type, the documentation
string of FORM when it is a top-level definition of a symbol of COMMON-LISP."
  (when (and (consp form) (symbolp (car form)))
    (flet ((note (name type string)
             (let ((symbol-name (%symbol-name-in-cl name)))
               (when (and symbol-name (stringp string))
                 (setf (gethash (list symbol-name type) table) string)))))
      (let ((head (symbol-name (car form))))
        (cond ((member head '("PROGN" "LOCALLY") :test #'string=)
               (dolist (subform (cdr form)) (note-documented-definition subform table)))
              ((string= head "EVAL-WHEN")
               (dolist (subform (cddr form)) (note-documented-definition subform table)))
              ((member head '("DEFUN" "DEFMACRO") :test #'string=)
               (note (second form) "FUNCTION" (%body-documentation (cdddr form))))
              ((member head '("DEFVAR" "DEFPARAMETER" "DEFCONSTANT") :test #'string=)
               (note (second form) "VARIABLE" (fourth form)))
              ((string= head "DEFGENERIC")
               (note (second form) "FUNCTION" (%option-documentation (cdddr form))))
              ((member head '("DEFCLASS" "DEFINE-CONDITION") :test #'string=)
               (note (second form) "TYPE" (%option-documentation (nthcdr 4 form))))
              ((string= head "DEFTYPE")
               (note (second form) "TYPE" (%body-documentation (cdddr form)))))))))

(defun documented-standard-definitions ()
  "The documentation strings that the sources of Core give symbols of
COMMON-LISP, as a list of (name documentation-type string), the last
definition of each name in the order of the boot. The sources are read by the
reader of the host, form by form; a form it cannot read is skipped."
  (let ((table (make-hash-table :test 'equal))
        (package (or (find-package "EIGL-CORE-SOURCES") (make-package "EIGL-CORE-SOURCES" :use '("COMMON-LISP")))))
    (dolist (file (butlast *core-files*))
      (with-open-file (stream (source-file file))
        (let ((*package* package) (*read-eval* nil))
          (loop (let ((form (handler-case (read stream nil stream)
                              (error () (read-line stream nil) :unreadable))))
                  (when (eq form stream) (return))
                  (note-documented-definition form table))))))
    (loop for (name type) being the hash-keys of table using (hash-value string)
          collect (list name type string))))

(defun run-documentation-test (kernel image)
  "Asks Core, from IMAGE on KERNEL, for the documentation of every symbol of
COMMON-LISP that its sources document, and returns true when each is the
string of its definition."
  (format t "~&Documentation of the standard symbols, from the image~%")
  (let* ((entries (documented-standard-definitions))
         (program (with-output-to-string (out)
                    (let ((*package* (find-package "KEYWORD")))
                      (format out "(let ((missing 0))~%  (dolist (entry '~S)~%" entries))
                    (format out "    (unless (equal (documentation (find-symbol (first entry) \"COMMON-LISP\") (intern (second entry) \"COMMON-LISP\")) (third entry))~%")
                    (format out "      (incf missing) (format t \"MISSING ~~A ~~A~~%\" (first entry) (second entry))))~%")
                    (format out "  (format t \"DOCUMENTED ~~D MISSING ~~D~~%\" ~D missing))" (length entries)))))
    (multiple-value-bind (output error status)
        (run-kernel kernel (list image "--noinform") (program-octets program))
      (let ((passed (and (zerop status) (search " MISSING 0" output))))
        (format t "~:[failed~%~A~A~;~D documented, passed~%~]" passed
                (if passed (length entries) output) error)
        passed))))

(defun core-boot-parts (table)
  "Return the parts of the input of the kernel that boot Core, as boot.lisp
describes, with the instruction table TABLE, the native code of the
instructions and the lowering of their actions before 99-image.lisp, and a
form that gives Core's own code
native code; with bytecode only, a form that turns native code off before
99-image.lisp. The input that follows is read and compiled by Core."
  (let ((bootstrap (source-file "src/00-bootstrap.lisp"))
        (compiler (source-file "src/01-compiler.lisp")))
    (append (list bootstrap table compiler (source-file "src/boot.lisp")
                  "(%compile-forms)" bootstrap compiler ":end-of-source"
                  "(%compile-forms)")
            (mapcar #'source-file (butlast *core-files*))
            (if *optimizing-compiler*
                ;; Core's functions are compiled again by the optimizing compiler.
                (list "(multiple-value-bind (count failed) (%recompile-core)
                          (format t \"~&Compiled again by the optimizing compiler: ~D~@[, not: ~S~]~%\" count failed))")
                (list "(setq eigenlisp::*optimizing-compiler* nil)"))
            (if *native-code*
                (list (native-table) (lowered-actions) (source-file (car (last *core-files*)))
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

(defun build-contrib (kernel image)
  "Compiles, from IMAGE on KERNEL, the modules distributed with Core into the
directory contrib/ beside the image, and returns true when each is compiled:
ASDF, from contrib/asdf/asdf.lisp of this repository (plan decision 2.26,
item 5)."
  (format t "~&Compilation of the modules of Core, from the image~%")
  (let* ((directory (merge-pathnames "contrib/" *build-directory*))
         (output (host-path (merge-pathnames "asdf.efasl" directory))))
    (ensure-directories-exist directory)
    (multiple-value-bind (text error status)
        (run-kernel kernel (list image "--noinform")
                    (program-octets
                     (format nil "(eigl:quit (if (compile-file ~S :output-file ~S) 0 1))"
                             (host-path (source-file "contrib/asdf/asdf.lisp")) output)))
      (declare (ignore text))
      (let ((passed (and (zerop status) (zerop (length error)) (probe-file output))))
        (format t "~:[failed~%~A~;passed~%~]" passed error)
        passed))))

(defun run-require-test (kernel image)
  "Loads ASDF by REQUIRE, from IMAGE on KERNEL, and returns true when its
version is that of the fork, REQUIRE does not load it twice, and ASDF has
added its provider of modules, which loads systems, to those of Core."
  (format t "~&ASDF by REQUIRE, from the image~%")
  (let* ((output (run-kernel kernel (list image "--noinform")
                             (program-octets "(require \"asdf\")"
                                             "(format t \"~&version: ~A~%\" (funcall (find-symbol \"ASDF-VERSION\" \"ASDF\")))"
                                             "(format t \"~&again: ~S~%\" (multiple-value-list (require :asdf)))"
                                             "(format t \"~&hooked: ~S~%\" (and (member (find-symbol \"MODULE-PROVIDE-ASDF\" \"ASDF\") eigl:*module-provider-functions*) t))")))
         (passed (and (search (format nil "version: 3.3.7~%") output)
                      (search "again: NIL" output)
                      (search "hooked: T" output))))
    (format t "~:[failed: ~A~%~;passed~%~]" passed output)
    passed))

(defun main ()
  "Build the kernel, run the tests and exit with their status."
  (ensure-directories-exist *build-directory*)
  (let ((kernel (eigl-vlm:build-seeded-vlm *build-directory* :os *os*))
        (table (merge-pathnames "vlm-instructions.lisp" *build-directory*)))
    (eigl-vlm:write-instruction-table table)
    (eigl-vlm:write-native-table (native-table) :os *os*)
    (eigl-vlm:write-lowered-actions (lowered-actions) :os *os*)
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
                   (run-repl-test kernel image)
                   (run-banner-test kernel image)
                   (run-optimizing-self-compilation-test kernel image)
                   (run-documentation-test kernel image)
                   ;; UIOP is not yet ported to Windows (the fork of ASDF, pull
                   ;; request 1), so ASDF is built and loaded on Linux only.
                   (if (eq *os* :windows)
                       (progn (format t "~&ASDF by REQUIRE: skipped on Windows, where UIOP is not yet ported~%") t)
                       (and (build-contrib kernel image)
                            (run-require-test kernel image))))))
      (uiop:quit (if (every #'identity results) 0 1)))))

(main)
