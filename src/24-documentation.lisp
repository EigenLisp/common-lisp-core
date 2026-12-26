;;;; 24-documentation.lisp
;;;; Documentation strings (CLHS DOCUMENTATION), compiler macros (CLHS 3.2.2.1)
;;;; and COMPUTE-APPLICABLE-METHODS.
;;;;
;;;; Copyright (c) 2026 The EigenLisp Contributors. MIT License.
;;;;
;;;; A documentation string is kept in an EQUAL hash table under the cons of
;;;; its object and its documentation type. The defining macros of the earlier
;;;; files discard their documentation strings; this file wraps each of them so
;;;; that its expansion first records the string. A compiler macro is kept, and
;;;; returned by COMPILER-MACRO-FUNCTION, but the compiler does not call it,
;;;; which the standard permits (CLHS 3.2.2.1.3).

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

(defgeneric documentation (x doc-type)
  (:documentation "The documentation string of X of DOC-TYPE, or NIL."))
(defmethod documentation ((x t) doc-type) (%documentation x doc-type))

(defgeneric (setf documentation) (new-value x doc-type)
  (:documentation "Sets the documentation string of X of DOC-TYPE to NEW-VALUE."))
(defmethod (setf documentation) (new-value (x t) doc-type) (%record-documentation x doc-type new-value))

;;; The defining macros record their documentation strings.

(defun %wrap-definer (name recorder)
  "Redefines the macro NAME so that its expansion first evaluates the forms
that RECORDER, a function of the macro form, returns."
  (let ((expander (macro-function name)))
    (%define-macro name
                   (lambda (form environment)
                     (let ((records (funcall recorder form))
                           (expansion (funcall expander form environment)))
                       (if records (append (list 'progn) records (list expansion)) expansion))))))

(defun %record-form (name doc-type string)
  "The forms that record STRING, when it is a string, as the documentation of
NAME of DOC-TYPE."
  (if (stringp string)
      (list (list '%record-documentation (list 'quote name) (list 'quote doc-type) string))
      nil))

(defun %body-documentation (body)
  "The documentation string at the head of BODY, or NIL."
  (second (%parse-body body t)))

(defun %option-documentation (options)
  "The documentation string of the option :DOCUMENTATION among OPTIONS."
  (second (assoc :documentation (remove-if-not #'consp options))))

(%wrap-definer 'defun (lambda (form) (%record-form (second form) 'function (%body-documentation (cdddr form)))))
(%wrap-definer 'defmacro (lambda (form) (%record-form (second form) 'function (%body-documentation (cdddr form)))))
(%wrap-definer 'defvar (lambda (form) (%record-form (second form) 'variable (fourth form))))
(%wrap-definer 'defparameter (lambda (form) (%record-form (second form) 'variable (fourth form))))
(%wrap-definer 'defconstant (lambda (form) (%record-form (second form) 'variable (fourth form))))
(%wrap-definer 'defgeneric (lambda (form) (%record-form (second form) 'function (%option-documentation (cdddr form)))))
(%wrap-definer 'defclass (lambda (form) (%record-form (second form) 'type (%option-documentation (cddddr form)))))
(%wrap-definer 'define-condition
               (lambda (form) (%record-form (second form) 'type (%option-documentation (cddddr form)))))
(%wrap-definer 'deftype (lambda (form) (%record-form (second form) 'type (%body-documentation (cdddr form)))))
(%wrap-definer 'defstruct
               (lambda (form)
                 (let ((name (if (consp (second form)) (car (second form)) (second form))))
                   (append (%record-form name 'structure (third form)) (%record-form name 'type (third form))))))
;; The documentation of a package is that of the package object, which a
;; package of the same name made later does not share.
(let ((expander (macro-function 'defpackage)))
  (%define-macro 'defpackage
                 (lambda (form environment)
                   (let ((string (%option-documentation (cddr form))) (name (string (second form))))
                     (if (stringp string)
                         `(progn ,(funcall expander form environment)
                                 (eval-when (:compile-toplevel :load-toplevel :execute)
                                   (%record-documentation (find-package ,name) t ,string)
                                   (find-package ,name)))
                         (funcall expander form environment))))))
(%wrap-definer 'define-modify-macro (lambda (form) (%record-form (second form) 'function (fifth form))))
(%wrap-definer 'define-setf-expander (lambda (form) (%record-form (second form) 'setf (%body-documentation (cdddr form)))))
(%wrap-definer 'defsetf
               (lambda (form)
                 (%record-form (second form) 'setf
                               (if (listp (third form)) (%body-documentation (cddddr form)) (fourth form)))))
(%wrap-definer 'define-method-combination
               (lambda (form)
                 (%record-form (second form) 'method-combination
                               (if (or (null (cddr form)) (keywordp (third form)))
                                   (getf (cddr form) :documentation)
                                   (%body-documentation
                                    (member-if-not (lambda (item)
                                                     (and (consp item) (member (car item) '(:arguments :generic-function))))
                                                   (cddddr form)))))))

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
