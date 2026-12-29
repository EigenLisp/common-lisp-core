;;;; merge.lisp
;;;; Merges the results of runs of ansi-test on EigenLisp Core, each of some of
;;;; the chapters, as the jobs of the workflow ansi-test write them, into one
;;;; directory of results:
;;;;
;;;;   sbcl --script test/ansi-test/merge.lisp RESULTS-DIRECTORY RUN-DIRECTORY ...
;;;;
;;;; Each RUN-DIRECTORY holds the summary.txt and the files of failing tests
;;;; that run.lisp writes. RESULTS-DIRECTORY receives a summary.txt with the rows
;;;; of every chapter, in the order of run.lisp, and their total; the files of
;;;; failing tests of every chapter; and suite-load-failures.txt of the first
;;;; run, since every run loads the same support files.
;;;;
;;;; Copyright (c) 2026 The EigenLisp Contributors. MIT License.

(require "asdf")

(defparameter *chapter-order*
  '("symbols" "eval-and-compile" "data-and-control-flow" "iteration" "objects" "conditions" "cons"
    "arrays" "hash-tables" "packages" "numbers" "sequences" "structures" "types-and-classes" "strings"
    "characters" "pathnames" "files" "streams" "printer" "reader" "system-construction" "environment"
    "misc")
  "The chapters of ansi-test, in the order of run.lisp.")

(defun summary-rows (directory)
  "The rows of the summary.txt of DIRECTORY, other than its heading and total:
for each chapter, a list of its name and its six counts."
  (let ((path (merge-pathnames "summary.txt" directory)))
    (when (probe-file path)
      (loop for line in (uiop:read-file-lines path)
            for words = (remove "" (uiop:split-string line :separator '(#\Space)) :test #'string=)
            when (and (= (length words) 7)
                      (not (member (first words) '("chapter" "total") :test #'string=)))
              collect (cons (first words) (mapcar #'parse-integer (rest words)))))))

(defun chapter-rank (row)
  "The position of the chapter of ROW in *CHAPTER-ORDER*, or a position after
every chapter there."
  (or (position (first row) *chapter-order* :test #'string=) (length *chapter-order*)))

(defun merge-results (results runs)
  "Writes to the directory RESULTS the merged results of the directories RUNS."
  (ensure-directories-exist results)
  (let ((rows (sort (loop for run in runs append (summary-rows run)) #'< :key #'chapter-rank))
        (sums (list 0 0 0 0 0 0)))
    (with-open-file (summary (merge-pathnames "summary.txt" results)
                             :direction :output :if-exists :supersede)
      (format summary "~&~24A ~7@A ~7@A ~7@A ~7@A ~7@A ~7@A~%"
              "chapter" "tests" "passed" "failed" "stopped" "not-run" "unloaded")
      (dolist (row rows)
        (setq sums (mapcar #'+ sums (rest row)))
        (format summary "~&~24A~{ ~7D~}~%" (first row) (rest row)))
      (format summary "~&~24A~{ ~7D~}~%" "total" sums))
    (dolist (run runs)
      (dolist (row (summary-rows run))
        (let ((file (merge-pathnames (format nil "~A.txt" (first row)) run)))
          (when (probe-file file)
            (uiop:copy-file file (merge-pathnames (file-namestring file) results))))))
    (let ((first-failures (find-if #'probe-file
                                   (mapcar (lambda (run) (merge-pathnames "suite-load-failures.txt" run))
                                           runs))))
      (when first-failures
        (uiop:copy-file first-failures (merge-pathnames "suite-load-failures.txt" results))))
    (format t "~&Merged ~D chapters from ~D runs~%" (length rows) (length runs))))

(destructuring-bind (results &rest runs) (uiop:command-line-arguments)
  (merge-results (uiop:ensure-directory-pathname results)
                 (mapcar #'uiop:ensure-directory-pathname runs)))
