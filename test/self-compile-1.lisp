;;;; self-compile-1.lisp
;;;; The first part of the self-compilation test of the compiler of EigenLisp
;;;; Core: reads the source of the compiler that follows it on the input, up to
;;;; the keyword :END-OF-SOURCE.
;;;;
;;;; Copyright (c) 2026 The EigenLisp Contributors. MIT License.

(defun read-source ()
  "Read forms from the standard input up to the keyword :END-OF-SOURCE, and
return them as a list."
  (let ((form (read)))
    (if (eq form :end-of-source) nil (cons form (read-source)))))

(setq *source* (read-source))
