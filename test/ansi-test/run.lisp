;;;; run.lisp
;;;; Runs ansi-test on EigenLisp Core, chapter by chapter, and writes the
;;;; results. Run with SBCL from the root of common-lisp-core, after test/run.lisp
;;;; has built build/eigenlisp and build/core.image:
;;;;
;;;;   sbcl --script test/ansi-test/run.lisp ANSI-TEST-DIRECTORY RESULTS-DIRECTORY [CHAPTER ...]
;;;;
;;;; It makes an image with the support files of ansi-test (suite.lisp), then
;;;; runs each chapter in a kernel of its own (chapter.lisp). Each test, and the
;;;; loading of each file, has a time limit of its own, from the line that
;;;; reports its start: a kernel that reports no progress within the limit is
;;;; stopped. When a kernel stops during a test, by the limit or otherwise, that
;;;; test is recorded as having stopped the kernel, and the chapter is run again
;;;; from the test after it. A test listed in expected-failures.sexp that fails
;;;; is counted as expected, apart from the other failures. The results are
;;;; written to RESULTS-DIRECTORY as summary.txt, one file of the tests that did
;;;; not pass for each chapter, and expected.txt, the outcome of each listed
;;;; test that was run: expected, or passed.
;;;;
;;;; Copyright (c) 2026 The EigenLisp Contributors. MIT License.

(require "asdf")

(defparameter *chapters*
  '("symbols" "eval-and-compile" "data-and-control-flow" "iteration" "objects" "conditions" "cons"
    "arrays" "hash-tables" "packages" "numbers" "sequences" "structures" "types-and-classes" "strings"
    "characters" "pathnames" "files" "streams" "printer" "reader" "system-construction" "environment"
    "misc")
  "The chapters of ansi-test, in the order of gclload2.lsp.")

(defparameter *time-limit* 600
  "The seconds that one test, or the loading of one file, may take: a kernel
that reports no progress for this long is stopped.")
(defparameter *suite-time-limit* 3600
  "The seconds that the kernel that makes the image of the suite may run.")
(defparameter *progress-words* '("START" "PASS" "FAIL" "LOADING" "LOADED" "TESTS" "DONE")
  "The first words of the lines by which a kernel reports progress.")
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

(defun output-lines (path)
  "The lines of the file PATH, written by a kernel."
  ;; A test may print a code point that is not a character of UTF-8, such as a
  ;; surrogate.
  (uiop:split-string (uiop:read-file-string path :external-format '(:utf-8 :replacement #\?))
                     :separator '(#\Newline)))

(defun progress-count (path)
  "The number of lines of the file PATH that report progress."
  (count-if (lambda (line) (member (line-word line) *progress-words* :test #'string=))
            (output-lines path)))

(defun run-kernel (image input &key (limit *time-limit*) progress)
  "Runs the kernel from IMAGE with INPUT as its standard input; returns the
lines of its output and its exit status, or :TIME-LIMIT when it was stopped by
the limit. With PROGRESS true, the kernel is stopped when it reports no
progress for LIMIT seconds, so that each test has a limit of its own;
otherwise when it runs for LIMIT seconds in all."
  (uiop:with-temporary-file (:pathname path :stream stream :direction :output)
    (write-string input stream)
    (finish-output stream)
    (close stream)
    (uiop:with-temporary-file (:pathname output-path)
      ;; The tests make and delete files, in a directory of their own.
      (let ((process (uiop:launch-program (list *kernel* image)
                                          :directory (ensure-directories-exist *scratch-directory*)
                                          :input path :output output-path :if-output-exists :supersede
                                          :error-output nil))
            (mark (get-universal-time))
            (seen 0)
            (stopped nil))
        (loop while (uiop:process-alive-p process)
              do (sleep 1)
                 (when progress
                   (let ((count (progress-count output-path)))
                     (when (/= count seen)
                       (setq seen count
                             mark (get-universal-time)))))
                 (when (> (- (get-universal-time) mark) limit)
                   (setq stopped t)
                   (uiop:terminate-process process :urgent t)
                   (return)))
        (let ((status (uiop:wait-process process)))
          (values (output-lines output-path) (if stopped :time-limit status)))))))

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
  (multiple-value-bind (lines status) (run-kernel *core-image* (concatenate 'string (prelude root) (file-text "suite.lisp"))
                                                  :limit *suite-time-limit*)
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

(defun read-expected-failures (path)
  "The names of the tests listed in the file PATH, in the format of ansi-test's
expected-failures/: unqualified symbols, read without evaluation. Signals an
error for a keyword, which there names a note to disable, since the runner
disables no note."
  (with-open-file (stream path)
    (let ((*package* (or (find-package "ANSI-EXPECTED") (make-package "ANSI-EXPECTED" :use nil)))
          (*read-eval* nil)
          (names nil))
      (loop for name = (read stream nil stream)
            until (eq name stream)
            do (when (or (not (symbolp name)) (keywordp name))
                 (error "~A lists ~S, which is not a test name; notes are not disabled." path name))
               (push (symbol-name name) names))
      (nreverse names))))

(defparameter *expected-failures*
  (read-expected-failures (merge-pathnames "expected-failures.sexp" *here*))
  "The names of the tests whose failure is expected.")

(defun make-scratch-of-files (chapter)
  "Makes the directory scratch/ in sandbox/ of the scratch directory, which
the chapter files makes and the streams chapter uses, before a chapter that
comes after files in the order of the suite. In a run of the whole suite the
files chapter has made it by then; on GitHub Actions each chapter runs in a
job of its own, without the chapters before it."
  (when (< (position "files" *chapters* :test #'string=)
           (or (position chapter *chapters* :test #'string=) 0))
    (ensure-directories-exist (merge-pathnames "sandbox/scratch/" *scratch-directory*))))

(defun run-chapter (root chapter)
  "Runs the tests of CHAPTER; returns an alist from test names to :PASS, :FAIL
or :STOPPED and, for a failure, its reason; the number of tests; and the load
failures."
  (refresh-scratch root)
  (make-scratch-of-files chapter)
  (let ((results nil) (total nil) (load-failures nil) (skipped-files nil)
        (reasons (make-hash-table :test #'equal)))
    (dotimes (attempt *attempts*)
      (let ((skip (mapcar #'car results)) (current nil) (done nil) (loading nil) (before (length results)))
        (multiple-value-bind (lines status)
            (run-kernel *suite-image*
                        (concatenate 'string (prelude root t)
                                     (format nil "(defvar *ansi-chapter* ~S)~%(defvar *ansi-skip* '~S)~%(defvar *ansi-skip-files* '~S)~%"
                                             chapter skip skipped-files)
                                     (file-text "chapter.lisp"))
                        :progress t)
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
                         (when (eq status :time-limit)
                           (setf (gethash current reasons)
                                 (format nil "exceeded the time limit of ~D seconds" *time-limit*)))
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
      (uiop:delete-file-if-exists (merge-pathnames "expected.txt" results))
      ;; The banner of the kernel under test, which runs every test.
      (format t "~&The Lisp under test, ~A ~A:~%" *kernel* *core-image*)
      (dolist (line (run-kernel *core-image* ""))
        (write-line line))
      ;; Compiled files that an earlier image wrote do not load in this one.
      (dolist (fasl (directory (merge-pathnames "**/*.efasl" root)))
        (delete-file fasl))
      (format t "~&Building the suite image~%")
      (build-suite root results)
      (refresh-scratch root t)
      (with-open-file (summary (merge-pathnames "summary.txt" results) :direction :output :if-exists :supersede)
        (format summary "~&~24A ~7@A ~7@A ~7@A ~8@A ~7@A ~7@A ~8@A~%"
                "chapter" "tests" "passed" "failed" "expected" "stopped" "not-run" "unloaded")
        (let ((sums (list 0 0 0 0 0 0 0)))
          (dolist (chapter (or chapters *chapters*))
            (format t "~&Chapter ~A~%" chapter)
            (multiple-value-bind (outcomes total load-failures) (run-chapter root chapter)
              (let* ((outcomes (mapcar (lambda (outcome)
                                         (if (and (eq (second outcome) :fail)
                                                  (member (first outcome) *expected-failures* :test #'string=))
                                             (list* (first outcome) :expected (cddr outcome))
                                             outcome))
                                       outcomes))
                     (passed (count :pass outcomes :key #'second))
                     (failed (count :fail outcomes :key #'second))
                     (expected (count :expected outcomes :key #'second))
                     (stopped (count :stopped outcomes :key #'second))
                     (not-run (max 0 (- total passed failed expected stopped)))
                     (row (list total passed failed expected stopped not-run (length load-failures))))
                (setq sums (mapcar #'+ sums row))
                (format summary "~&~24A ~{~7D ~7D ~7D ~8D ~7D ~7D ~8D~}~%" chapter row)
                (finish-output summary)
                (format t "~&  ~{~A tests, ~A passed, ~A failed, ~A expected, ~A stopped, ~A not run, ~A forms not loaded~}~%" row)
                ;; The outcome of each listed test that was run.
                (with-open-file (out (merge-pathnames "expected.txt" results)
                                     :direction :output :if-exists :append :if-does-not-exist :create)
                  (dolist (outcome outcomes)
                    (when (member (first outcome) *expected-failures* :test #'string=)
                      (format out "~A ~(~A~)~@[ ~A~]~%" (first outcome)
                              (if (eq (second outcome) :pass) :passed (second outcome)) (third outcome)))))
                (with-open-file (out (merge-pathnames (format nil "~A.txt" chapter) results)
                                     :direction :output :if-exists :supersede)
                  (dolist (outcome outcomes)
                    (unless (member (second outcome) '(:pass :expected))
                      (format out "~A ~(~A~)~@[ ~A~]~%" (first outcome) (second outcome) (third outcome))))
                  (dolist (failure load-failures)
                    (format out "not-loaded ~A~%" failure))))))
          (format summary "~&~24A ~{~7D ~7D ~7D ~8D ~7D ~7D ~8D~}~%" "total" sums))))))

(main (uiop:command-line-arguments))
