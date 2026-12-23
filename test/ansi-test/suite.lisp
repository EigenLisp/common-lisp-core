;;;; suite.lisp
;;;; Makes an image of EigenLisp Core with the support files of ansi-test and
;;;; RT loaded, as init.lsp and gclload1.lsp load them. Read by Core after
;;;; *ANSI-ROOT* and *ANSI-IMAGE* are set and loader.lisp is loaded.
;;;;
;;;; Copyright (c) 2026 The EigenLisp Contributors. MIT License.

(in-package :eigenlisp-system)

(defvar cl-user::*aux-dir* (pathname (ansi-path "auxiliary/")))
(let ((*package* (find-package "COMMON-LISP-USER")))
  (dolist (name '("compile-and-load.lsp" "rt-package.lsp" "rt.lsp" "cl-test-package.lsp"))
    (ansi-load name)))
(in-package :cl-test)
(cl:dolist (eigenlisp-system::name '("auxiliary/ansi-aux-macros.lsp" "universe.lsp" "auxiliary/random-aux.lsp"
                            "auxiliary/ansi-aux.lsp" "cl-symbol-names.lsp" "notes.lsp"))
  (eigenlisp-system::ansi-load eigenlisp-system::name))
(in-package :eigenlisp-system)
(format t "~&SUITE-FAILURES ~D~%" (length *ansi-load-failures*))
(dolist (failure (reverse *ansi-load-failures*))
  (format t "~&LOAD-FAILURE ~A ~S ~A~%" (first failure) (second failure) (third failure)))
(setq *ansi-load-failures* nil)
(eigenlisp:save-image-and-quit *ansi-image* #'%repl)
