;;;; 99-image.lisp
;;;; Images of Core, and the top level an image starts in.
;;;;
;;;; Copyright (c) 2026 The EigenLisp Contributors. MIT License.
;;;;
;;;; An image is saved from the top level, with no special bindings in effect.
;;;; The kernel started with the path of an image as its argument calls the
;;;; function saved with it.

(defun save-image (path function)
  "Saves the heap to the file PATH, a string, as an image that starts by
calling FUNCTION with no arguments. Returns true when the image is written."
  (%save-image function (%list-to-octets (append (%string-codes path 0) (list 0)))))

(defun %toplevel ()
  "Discards the input buffered when the image was saved, then reads forms
from the standard input and compiles and evaluates each, until the end of the
input; then exits with status 0."
  (%discard-input)
  (setq *reader-pushback* nil)
  (loop (let ((form (read nil nil (%unbound))))
          (when (%end-of-input-p form) (%halt 0))
          (compile-toplevel form))))
