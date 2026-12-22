;;;; 99-image.lisp
;;;; Images of Core.
;;;;
;;;; Copyright (c) 2026 The EigenLisp Contributors. MIT License.
;;;;
;;;; An image is saved from the top level, with no special bindings in effect.
;;;; The kernel started with the path of an image as its argument calls the
;;;; function saved with it, usually %REPL.

(defun save-image (path function)
  "Saves the heap to the file PATH, a string, as an image that starts by
calling FUNCTION with no arguments. Returns true when the image is written."
  (%save-image function (%list-to-octets (append (%string-codes path 0) (list 0)))))

;;; The extensions of EigenLisp, exported from the package EIGENLISP.
(import (list (intern "SAVE-IMAGE") (intern "*EVALUATOR-MODE*") (intern "QUIT")) "EIGENLISP")
(export (list (intern "SAVE-IMAGE") (intern "*EVALUATOR-MODE*") (intern "QUIT")) "EIGENLISP")
