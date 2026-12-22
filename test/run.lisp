;;;; run.lisp
;;;; Builds the seeded VLM kernel and runs the tests of EigenLisp Core on it.
;;;;
;;;; Copyright (c) 2026 The EigenLisp Contributors. MIT License.
;;;;
;;;; Usage: sbcl --script test/run.lisp, from the root of this repository. The
;;;; repositories metamachine and virtual-lisp-machine are found in the
;;;; directories named by the environment variables EIGL_METAMACHINE and
;;;; EIGL_VLM, or beside this repository. The exit status is 0 when every test
;;;; passes.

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

(defun run-test (name kernel &rest parts)
  "Run the program of PARTS on KERNEL, print its output, and return true when
its exit status is 0."
  (format t "~&~A~%" name)
  (multiple-value-bind (output error status)
      (eigl-vlm:run-program kernel (apply #'program-octets parts))
    (format t "~A" output)
    (unless (zerop status)
      (format t "~A~&exit status ~D~%" error status))
    (zerop status)))

(defun main ()
  "Build the kernel, run the tests and exit with their status."
  (ensure-directories-exist *build-directory*)
  (let ((kernel (eigl-vlm:build-seeded-vlm *build-directory*))
        (table (merge-pathnames "vlm-instructions.lisp" *build-directory*)))
    (eigl-vlm:write-instruction-table table)
    (let* ((bootstrap (merge-pathnames "src/00-bootstrap.lisp" (uiop:getcwd)))
           (compiler (merge-pathnames "src/01-compiler.lisp" (uiop:getcwd)))
           (results
             (list (run-test "Compiler tests" kernel bootstrap table compiler
                             (merge-pathnames "test/compiler-tests.lisp" (uiop:getcwd)))
                   (run-test "Self-compilation" kernel bootstrap table compiler
                             (merge-pathnames "test/self-compile-1.lisp" (uiop:getcwd))
                             bootstrap compiler ":end-of-source"
                             (merge-pathnames "test/self-compile-2.lisp" (uiop:getcwd))))))
      (uiop:quit (if (every #'identity results) 0 1)))))

(main)
