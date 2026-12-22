;;;; boot.lisp
;;;; The driver of the boot of EigenLisp Core, in the language of the seed.
;;;;
;;;; Copyright (c) 2026 The EigenLisp Contributors. MIT License.
;;;;
;;;; The boot reads, from the standard input of the kernel:
;;;;
;;;; 1. 00-bootstrap.lisp, the instruction table and 01-compiler.lisp, which the
;;;;    seed evaluates;
;;;; 2. this file, then (%COMPILE-FORMS) followed by 00-bootstrap.lisp and
;;;;    01-compiler.lisp again and :END-OF-SOURCE, which compiles both, so that
;;;;    the compiler runs compiled;
;;;; 3. (%COMPILE-FORMS) followed by the source of Core proper, from
;;;;    02-macros.lisp on, and :END-OF-SOURCE.
;;;;
;;;; Forms after that are evaluated by the seed, and usually hand control to
;;;; compiled code.

;;; Compiles and runs each form read, up to the keyword :END-OF-SOURCE.
(defun %compile-forms ()
  (let ((form (read)))
    (unless (eq form :end-of-source)
      (compile-toplevel form)
      (%compile-forms))))
