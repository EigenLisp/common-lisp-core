;;;; run.lisp
;;;; Runs ansi-test on EigenLisp Core, chapter by chapter, and writes the
;;;; results. Run with SBCL from the root of common-lisp-core, after test/run.lisp
;;;; has built build/eigenlisp and build/core.image:
;;;;
;;;;   sbcl --script test/ansi-test/run.lisp ANSI-TEST-DIRECTORY RESULTS-DIRECTORY [CHAPTER ...]
;;;;
;;;; It makes an image with the support files of ansi-test (suite.lisp), then
;;;; runs each chapter in a kernel of its own (chapter.lisp) under a time limit.
;;;; When a kernel stops during a test, by the limit or otherwise, that test is
;;;; recorded as having stopped the kernel, and the chapter is run again from
;;;; the test after it. The results are written to RESULTS-DIRECTORY as
;;;; summary.txt and one file of failing tests for each chapter.
;;;;
;;;; Copyright (c) 2026 The EigenLisp Contributors. MIT License.

(require "asdf")

(defparameter *chapters*
  '("symbols" "eval-and-compile" "data-and-control-flow" "iteration" "objects" "conditions" "cons"
    "arrays" "hash-tables" "packages" "numbers" "sequences" "structures" "types-and-classes" "strings"
    "characters" "pathnames" "files" "streams" "printer" "reader" "system-construction" "environment"
    "misc")
  "The chapters of ansi-test, in the order of gclload2.lsp.")

(defparameter *time-limit* 600 "The seconds a kernel may run before it is stopped.")
(defparameter *attempts* 200 "The most kernels run for one chapter.")

(defparameter *core-directory* (uiop:getcwd))
(defparameter *here* (merge-pathnames "test/ansi-test/" *core-directory*))
(defparameter *kernel* (namestring (merge-pathnames "build/eigenlisp" *core-directory*)))
(defparameter *core-image* (namestring (merge-pathnames "build/core.image" *core-directory*)))
(defparameter *suite-image* (namestring (merge-pathnames "build/ansi-suite.image" *core-directory*)))
(defparameter *scratch-directory* (merge-pathnames "build/ansi-scratch/" *core-directory*)
  "The directory in which the kernels run, where the tests make their files.")

(defun file-text (name)
  "The text of the file NAME of this directory."
  (uiop:read-file-string (merge-pathnames name *here*)))

(defun run-kernel (image input)
  "Runs the kernel from IMAGE with INPUT as its standard input, under the time
limit; returns the lines of its output and its exit status."
  (uiop:with-temporary-file (:pathname path :stream stream :direction :output)
    (write-string input stream)
    (finish-output stream)
    (close stream)
    (multiple-value-bind (output error-output status)
        ;; The tests make and delete files, in a directory of their own.
        (uiop:run-program (list "timeout" (princ-to-string *time-limit*) *kernel* image)
                          :directory (ensure-directories-exist *scratch-directory*)
                          :input path :output :string :error-output :string :ignore-error-status t
                          ;; A test may print a code point that is not a
                          ;; character of UTF-8, such as a surrogate.
                          :external-format '(:utf-8 :replacement #\?))
      (declare (ignore error-output))
      (values (uiop:split-string output :separator '(#\Newline)) status))))

(defun prelude (root &optional testing)
  "Forms that set up the loader in a kernel. A kernel TESTING, unlike the one
that builds the image of the suite, works in the directory sandbox/, as the
suite's own doit2.lsp sets it once the suite is loaded."
  (format nil "(in-package :eigenlisp-system)~%(setq *repl-quiet* t)~%~:[~;(setq *default-pathname-defaults* (truename \"sandbox/\"))~%~](defvar *ansi-root* ~S)~%(defvar *ansi-image* ~S)~%(load ~S)~%"
          testing root *suite-image* (namestring (merge-pathnames "loader.lisp" *here*))))

(defun line-word (line)
  "The first word of LINE, and the rest."
  (let ((space (position #\Space line)))
    (if space (values (subseq line 0 space) (subseq line (1+ space))) (values line ""))))

(defun build-suite (root results)
  "Makes the image of the suite; writes the forms of the support files that
failed to load to RESULTS."
  (multiple-value-bind (lines status) (run-kernel *core-image* (concatenate 'string (prelude root) (file-text "suite.lisp")))
    (with-open-file (out (merge-pathnames "suite-load-failures.txt" results)
                         :direction :output :if-exists :supersede)
      (dolist (line lines)
        (when (eql 0 (search "LOAD-FAILURE " line)) (write-line (subseq line 13) out))))
    (unless (and (eql status 0) (probe-file *suite-image*))
      (error "The suite image was not made: status ~A~%~{~A~%~}" status (last lines 20)))))

(defun refresh-scratch (root &optional fresh)
  "Copies the files of the directory sandbox/ of the suite at ROOT into the
directory sandbox/ of the scratch directory, emptied first when FRESH. The
kernels run in the scratch directory, as the suite runs in its root, and the
tests make and read their files in sandbox/, which the logical host CLTEST of
the suite names. As in a run of the whole suite, what one chapter leaves there,
such as the directory scratch/ that the chapter files makes, stays for the next."
  (when (and fresh (probe-file *scratch-directory*))
    (uiop:delete-directory-tree *scratch-directory* :validate t))
  (let ((sandbox (merge-pathnames "sandbox/" *scratch-directory*)))
    (ensure-directories-exist sandbox)
    (dolist (file (uiop:directory-files (merge-pathnames "sandbox/" (uiop:ensure-directory-pathname root))))
      (uiop:copy-file file (merge-pathnames (file-namestring file) sandbox)))))

(defun run-chapter (root chapter)
  "Runs the tests of CHAPTER; returns an alist from test names to :PASS, :FAIL
or :STOPPED and, for a failure, its reason; the number of tests; and the load
failures."
  (refresh-scratch root)
  (let ((results nil) (total nil) (load-failures nil) (skipped-files nil)
        (reasons (make-hash-table :test #'equal)))
    (dotimes (attempt *attempts*)
      (let ((skip (mapcar #'car results)) (current nil) (done nil) (loading nil) (before (length results)))
        (multiple-value-bind (lines status)
            (run-kernel *suite-image*
                        (concatenate 'string (prelude root t)
                                     (format nil "(defvar *ansi-chapter* ~S)~%(defvar *ansi-skip* '~S)~%(defvar *ansi-skip-files* '~S)~%"
                                             chapter skip skipped-files)
                                     (file-text "chapter.lisp")))
          (dolist (line lines)
            (multiple-value-bind (word rest) (line-word line)
              (cond ((string= word "START") (setq current rest))
                    ((string= word "LOADING") (setq loading rest))
                    ((string= word "LOADED") (setq loading nil))
                    ((string= word "PASS") (push (cons rest :pass) results) (setq current nil))
                    ((string= word "FAIL") (push (cons rest :fail) results) (setq current nil))
                    ((string= word "REASON")
                     (let ((space (position #\Space rest)))
                       (when space (setf (gethash (subseq rest 0 space) reasons) (subseq rest (1+ space))))))
                    ((string= word "TESTS") (setq total (or total (parse-integer rest))))
                    ((and (string= word "LOAD-FAILURE") (null skip)) (push rest load-failures))
                    ((string= word "DONE") (setq done t)))))
          (cond (done (return))
                (current (push (cons current :stopped) results)
                         (format t "~&  ~A: the kernel stopped in ~A (status ~A)~%" chapter current status))
                ;; A file during whose loading the kernel stopped is not loaded
                ;; again; the forms of other files that failed to load are
                ;; collected again.
                (loading (push loading skipped-files)
                         (setq load-failures nil)
                         (format t "~&  ~A: the kernel stopped loading ~A (status ~A)~%" chapter loading status))
                ;; Stopped outside a test and a file, between tests: run again
                ;; when this attempt recorded new results, and otherwise end.
                ((> (length results) before)
                 (format t "~&  ~A: the kernel stopped between tests (status ~A)~%" chapter status))
                (t (format t "~&  ~A: the kernel stopped before the tests (status ~A)~%" chapter status)
                   (return))))))
    (values (mapcar (lambda (outcome) (list (car outcome) (cdr outcome) (gethash (car outcome) reasons)))
                    (reverse results))
            (or total 0)
            (append (reverse load-failures) (mapcar (lambda (file) (format nil "~A the kernel stopped loading the file" file)) skipped-files)))))

(defun main (arguments)
  (destructuring-bind (root results &rest chapters) arguments
    (let ((root (namestring (uiop:ensure-directory-pathname (truename root))))
          (results (uiop:ensure-directory-pathname results)))
      (ensure-directories-exist results)
      ;; Compiled files that an earlier image wrote do not load in this one.
      (dolist (fasl (directory (merge-pathnames "**/*.fasl" root)))
        (delete-file fasl))
      (format t "~&Building the suite image~%")
      (build-suite root results)
      (refresh-scratch root t)
      (with-open-file (summary (merge-pathnames "summary.txt" results) :direction :output :if-exists :supersede)
        (format summary "~&~24A ~7@A ~7@A ~7@A ~7@A ~7@A ~7@A~%"
                "chapter" "tests" "passed" "failed" "stopped" "not-run" "unloaded")
        (let ((sums (list 0 0 0 0 0 0)))
          (dolist (chapter (or chapters *chapters*))
            (format t "~&Chapter ~A~%" chapter)
            (multiple-value-bind (outcomes total load-failures) (run-chapter root chapter)
              (let* ((passed (count :pass outcomes :key #'second))
                     (failed (count :fail outcomes :key #'second))
                     (stopped (count :stopped outcomes :key #'second))
                     (not-run (max 0 (- total passed failed stopped)))
                     (row (list total passed failed stopped not-run (length load-failures))))
                (setq sums (mapcar #'+ sums row))
                (format summary "~&~24A~{ ~7D~}~%" chapter row)
                (finish-output summary)
                (format t "~&  ~{~A tests, ~A passed, ~A failed, ~A stopped, ~A not run, ~A forms not loaded~}~%" row)
                (with-open-file (out (merge-pathnames (format nil "~A.txt" chapter) results)
                                     :direction :output :if-exists :supersede)
                  (dolist (outcome outcomes)
                    (unless (eq (second outcome) :pass)
                      (format out "~A ~(~A~)~@[ ~A~]~%" (first outcome) (second outcome) (third outcome))))
                  (dolist (failure load-failures)
                    (format out "not-loaded ~A~%" failure))))))
          (format summary "~&~24A~{ ~7D~}~%" "total" sums))))))

(main (uiop:command-line-arguments))
