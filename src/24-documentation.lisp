;;;; 24-documentation.lisp
;;;; Documentation strings (CLHS DOCUMENTATION), compiler macros (CLHS 3.2.2.1)
;;;; and COMPUTE-APPLICABLE-METHODS.
;;;;
;;;; Copyright (c) 2026 The EigenLisp Contributors. MIT License.
;;;;
;;;; A documentation string is kept in an EQUAL hash table under the cons of
;;;; its object and its documentation type. The defining macros record their
;;;; strings from 02-macros.lisp on, where %RECORD-DOCUMENTATION keeps them in
;;;; a list until this file makes the table and moves them into it. A compiler
;;;; macro is kept, and returned by COMPILER-MACRO-FUNCTION, but the compiler
;;;; does not call it, which the standard permits (CLHS 3.2.2.1.3).

(defvar *documentation* (make-hash-table :test 'equal)
  "The documentation strings, under the cons of the object and the
documentation type.")

(defun %documentation-key (object doc-type)
  "The key of the documentation of OBJECT of DOC-TYPE: a function or class is
documented under T, whether DOC-TYPE is T or FUNCTION or TYPE."
  (cons object (if (and (or (functionp object) (%class-p object)) (member doc-type '(function type)))
                   t
                   doc-type)))

(defun %documentation (object doc-type)
  "The documentation string of OBJECT of DOC-TYPE, or NIL."
  (multiple-value-bind (string found) (gethash (%documentation-key object doc-type) *documentation*)
    (cond (found string)
          ((and (%class-p object) (member doc-type '(t type)) (%class-name object))
           (values (gethash (cons (%class-name object) 'type) *documentation*)))
          (t nil))))

(defun %record-documentation (object doc-type string)
  "Records STRING as the documentation of OBJECT of DOC-TYPE, or removes it
when STRING is NIL; returns STRING."
  (if string
      (setf (gethash (%documentation-key object doc-type) *documentation*) string)
      (remhash (%documentation-key object doc-type) *documentation*))
  string)

;; The strings recorded before this file, oldest first, so that a later
;; definition's string replaces an earlier one's.
(dolist (entry (reverse *%pending-documentation*))
  (apply #'%record-documentation entry))
(setq *%pending-documentation* nil)

(defgeneric documentation (x doc-type)
  (:documentation "The documentation string of X of DOC-TYPE, or NIL."))
(defmethod documentation ((x t) doc-type) (%documentation x doc-type))

(defgeneric (setf documentation) (new-value x doc-type)
  (:documentation "Sets the documentation string of X of DOC-TYPE to NEW-VALUE."))
(defmethod (setf documentation) (new-value (x t) doc-type) (%record-documentation x doc-type new-value))

;;; Compiler macros

(defun compiler-macro-function (name &optional environment)
  "The compiler macro function of NAME, or NIL."
  (if (symbolp name) (get name '%compiler-macro) (get (second name) '%setf-compiler-macro)))

(defun (setf compiler-macro-function) (function name &optional environment)
  (if (symbolp name)
      (%put name '%compiler-macro function)
      (%put (second name) '%setf-compiler-macro function))
  function)

(defmacro define-compiler-macro (name lambda-list &body body)
  "Defines the compiler macro of the function NAME. The compiler of Core does
not call compiler macros; COMPILER-MACRO-FUNCTION and FUNCALL of it work."
  `(progn
     ,@(%record-form name 'compiler-macro (%body-documentation body))
     (eval-when (:compile-toplevel :load-toplevel :execute)
       (setf (compiler-macro-function ',name)
             ,(%macro-expander (if (symbolp name) name (second name)) lambda-list body))
       ',name)))

;;; Methods

(defgeneric compute-applicable-methods (generic-function arguments)
  (:documentation "The methods of GENERIC-FUNCTION applicable to ARGUMENTS, most
specific first."))
(defmethod compute-applicable-methods ((generic-function standard-generic-function) arguments)
  (%applicable-methods (%generic-function-record generic-function) arguments))
