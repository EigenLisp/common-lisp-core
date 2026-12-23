;;;; chapter.lisp
;;;; Runs the tests of one chapter of ansi-test in the image that suite.lisp
;;;; makes. Read by Core after *ANSI-CHAPTER*, the name of the directory of the
;;;; chapter, *ANSI-SKIP*, the names of tests not to run, and *ANSI-SKIP-FILES*,
;;;; the files not to load, are set.
;;;;
;;;; Each file is reported as it is loaded, LOADING, and each test as it starts
;;;; and ends, START then PASS or FAIL, so that a file or a test during which
;;;; the kernel stops is known. A test that fails is followed by REASON: the
;;;; values RT reports that it returned, or what ended it, on one line, with
;;;; control characters written as ^@ to ^_ and ^?.
;;;;
;;;; Copyright (c) 2026 The EigenLisp Contributors. MIT License.

(in-package :eigenlisp-system)

(let* ((directory (concatenate 'string *ansi-chapter* "/"))
       (forms nil))
  (let ((stream (make-string-input-stream (%octets-string (%read-whole-file (ansi-path (concatenate 'string directory "load.lsp"))))))
        (eof (list :eof))
        (*package* (find-package "CL-TEST")))
    (loop (let ((form (handler-case (read stream nil eof) (error () eof))))
            (when (eq form eof) (return))
            (push form forms))))
  (let ((*package* (find-package "CL-TEST")))
    (dolist (name (mapcan (lambda (form) (ansi-load-names form directory)) (nreverse forms)))
      (unless (member name *ansi-skip-files* :test #'string=)
        (format t "~&LOADING ~A~%" name)
        (finish-output)
        (multiple-value-bind (count failed) (ansi-load name)
          (format t "~&LOADED ~A ~D ~D~%" name count failed))))))
(defun ansi-one-line (text limit)
  "TEXT on one line, with each run of whitespace as one space, cut to LIMIT
characters."
  (let ((out (make-string-output-stream)) (space nil) (count 0))
    (dotimes (index (length text))
      (let ((char (char text index)))
        (cond ((member char '(#\Space #\Tab #\Newline #\Return)) (setq space t))
              ((< count limit)
               (when (and space (> count 0))
                 (write-char #\Space out)
                 (incf count))
               (setq space nil)
               ;; A control character is written as a caret and the character
               ;; 64 above it, as ^@ for NUL, so that the line stays text.
               (let ((code (char-code char)))
                 (if (or (< code 32) (= code 127))
                     (progn (write-char #\^ out) (write-char (code-char (logxor code 64)) out))
                     (write-char char out)))
               (incf count)))))
    (get-output-stream-string out)))

(defun ansi-failure-reason (report)
  "The part of RT's REPORT of a failed test that gives the values the test
returned, on one line."
  (let ((start (search "Actual value" report)))
    (ansi-one-line (if start (subseq report start) report) 240)))

(dolist (failure (reverse *ansi-load-failures*))
  (format t "~&LOAD-FAILURE ~A ~S ~A~%" (first failure) (second failure)
          (let ((message (or (third failure) "")))
            (substitute #\Space #\Newline (subseq message 0 (min 160 (length message)))))))
(let ((entries (cdr (symbol-value (find-symbol "*ENTRIES*" "REGRESSION-TEST"))))
      (do-entry (symbol-function (find-symbol "DO-ENTRY" "REGRESSION-TEST")))
      (name-of (symbol-function (find-symbol "NAME" "REGRESSION-TEST")))
      (sink (make-string-output-stream))
      (*package* (find-package "CL-TEST")))
  (format t "~&TESTS ~D~%" (length entries))
  (finish-output)
  (dolist (entry entries)
    (let ((name (symbol-name (funcall name-of entry))))
      (unless (member name *ansi-skip* :test #'string=)
        (format t "~&START ~A~%" name)
        (finish-output)
        ;; A test that invokes ABORT, or a restart that ABORT stands for here,
        ;; ends itself as a failure, not the loop.
        (let* ((ended nil)
               (passed (restart-case (handler-case (funcall do-entry entry sink)
                                       (error (condition)
                                         (setq ended (format nil "~A: ~A" (type-of condition)
                                                             (handler-case (princ-to-string condition)
                                                               (error () "?"))))
                                         nil))
                         (abort () :report "Abandon the test."
                           (setq ended "the test invoked ABORT")
                           nil)))
               (report (get-output-stream-string sink)))
          (format t "~&~:[FAIL~;PASS~] ~A~%" passed name)
          (unless passed
            (format t "~&REASON ~A ~A~%" name
                    (if ended (ansi-one-line ended 240) (ansi-failure-reason report))))
          (finish-output))))))
(format t "~&DONE~%")
(%halt 0)
