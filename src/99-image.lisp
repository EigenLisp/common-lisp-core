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
  ;; The local time zone is read again by the process that starts the image.
  (setq *%time-zone-rule* nil)
  (%save-image function (%list-to-octets (append (%string-codes (%character-string path) 0) (list 0)))))

(defun save-image-and-quit (path function)
  "Saves an image to the file PATH, a string, that starts by calling FUNCTION,
and ends the program, with status 0 when the image is written. Called from a
form that the read-eval-print loop evaluates, it saves the image once that
form is abandoned, outside the special bindings of the loop."
  (throw '%save-image-request (list path function)))

;;; The extensions of EigenLisp, exported from the package EIGENLISP.
(let ((names (list (intern "SAVE-IMAGE") (intern "SAVE-IMAGE-AND-QUIT") (intern "*EVALUATOR-MODE*")
                   (intern "QUIT") (intern "WITH-FLOAT-TRAPS-MASKED"))))
  (import names "EIGENLISP")
  (export names "EIGENLISP"))

;;; In the image, ENSURE-GENERIC-FUNCTION, DEFGENERIC and DEFMETHOD signal an
;;; error for a name of an ordinary function, of the standard or not (CLHS,
;;; ENSURE-GENERIC-FUNCTION; plan decision 2.17).
(setq *%standard-functions-become-generic* nil)
