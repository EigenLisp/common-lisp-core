;;;; 29-objects.lisp
;;;; The generic functions that the object system calls when a slot or a
;;;; method is missing (CLHS 7.7: SLOT-MISSING, SLOT-UNBOUND,
;;;; NO-APPLICABLE-METHOD, NO-NEXT-METHOD), ADD-METHOD, FUNCTION-KEYWORDS, and
;;;; the errors of method combination.
;;;;
;;;; Copyright (c) 2026 The EigenLisp Contributors. MIT License.
;;;;
;;;; A method of 08-clos.lisp is a structure of three slots. The generic
;;;; function of a method, once it is added to one, and the lambda list of its
;;;; DEFMETHOD form are kept in the table *%METHOD-INFORMATION*.

(define-condition unbound-slot (cell-error)
  ((instance :initarg :instance :reader unbound-slot-instance))
  (:report (lambda (condition stream)
             (format stream "The slot ~S of ~S is unbound."
                     (cell-error-name condition) (unbound-slot-instance condition)))))

(define-condition %missing-slot (cell-error)
  ((instance :initarg :instance :reader %missing-slot-instance))
  (:report (lambda (condition stream)
             (format stream "~S has no slot named ~S."
                     (%missing-slot-instance condition) (cell-error-name condition)))))

;;; Methods

(defvar *%method-information* (make-hash-table :test 'eq)
  "For each method: a cons of its generic function, or NIL, and the lambda list
of its DEFMETHOD form, or NIL.")

(defun %method-generic-function (method) (car (gethash method *%method-information*)))
(defun %method-defined-lambda-list (method) (cdr (gethash method *%method-information*)))

(defun %note-method (method generic-function lambda-list)
  (setf (gethash method *%method-information*) (cons generic-function lambda-list)))

(defun %add-method (record method)
  "Adds METHOD to the generic function of RECORD, in place of a method of the
same qualifiers and specializers."
  (%structure-set record 2
                  (cons method
                        (remove-if (lambda (m)
                                     (and (equal (%method-qualifiers m) (%method-qualifiers method))
                                          (equal (%method-specializers m) (%method-specializers method))))
                                   (%generic-function-methods record))))
  (%note-method method (%generic-function-of-record record) (%method-defined-lambda-list method))
  ;; The cache of effective methods of a combination no longer holds.
  (when (%structure-ref record 4) (clrhash (%structure-ref record 4)))
  method)

(defun add-method (generic-function method)
  "Adds METHOD to GENERIC-FUNCTION; an error if it belongs to another."
  (let ((record (%generic-function-record generic-function)))
    (unless record (error 'type-error :datum generic-function :expected-type 'generic-function))
    (let ((owner (%method-generic-function method)))
      (when (and owner (not (eq owner generic-function)))
        (error "~S is a method of another generic function, ~S." method owner)))
    (%add-method record method)
    generic-function))

(defun function-keywords (method)
  "The keywords of the lambda list of METHOD, and whether it has
&ALLOW-OTHER-KEYS."
  (let* ((lambda-list (%method-defined-lambda-list method))
         (keys (cdr (member '&key lambda-list))))
    (values (mapcar (lambda (parameter)
                      (cond ((symbolp parameter) (intern (symbol-name parameter) "KEYWORD"))
                            ((consp (car parameter)) (car (car parameter)))
                            (t (intern (symbol-name (car parameter)) "KEYWORD"))))
                    (ldiff keys (member-if (lambda (x) (member x lambda-list-keywords)) keys)))
            (and (member '&allow-other-keys lambda-list) t))))

(defmacro defmethod (name &rest parts)
  "Adds a method to the generic function NAME, made when it does not exist."
  (multiple-value-bind (qualifiers lambda-list body) (%parse-defmethod parts)
    (let* ((required (subseq lambda-list 0 (%required-count lambda-list)))
           (specializers (mapcar (lambda (p) (if (consp p) (cadr p) t)) required))
           (arguments (gensym "ARGUMENTS"))
           (next (gensym "NEXT"))
           (method (gensym "METHOD"))
           (parsed (%parse-body body t))
           (block-name (if (consp name) (cadr name) name))
           (plain (%method-lambda-list lambda-list)))
      `(progn
         (ensure-generic-function ',name :lambda-list ',plain)
         (let ((,method (%make-method ',qualifiers (list ,@(mapcar #'%specializer-form specializers)) nil)))
           (%note-method ,method nil ',plain)
           (%structure-set ,method 2
                           (lambda (,arguments ,next)
                             (flet ((call-next-method (&rest arguments)
                                      (if ,next
                                          (%call-next-method (or arguments ,arguments) ,next)
                                          (apply #'no-next-method (%method-generic-function ,method) ,method
                                                 (or arguments ,arguments))))
                                    (next-method-p () (not (null ,next))))
                               (apply (lambda ,plain
                                        ,@(first parsed)
                                        (block ,block-name ,@(third parsed)))
                                      ,arguments))))
           (%add-method (gethash ',name *generic-functions*) ,method))))))

;;; Dispatch calls NO-APPLICABLE-METHOD when no method applies.

(defun %dispatch-standard (record arguments)
  (let* ((methods (%applicable-methods record arguments))
         (primaries (remove-if-not (lambda (m) (null (%method-qualifiers m))) methods))
         (befores (remove-if-not (lambda (m) (equal (%method-qualifiers m) '(:before))) methods))
         (afters (reverse (remove-if-not (lambda (m) (equal (%method-qualifiers m) '(:after))) methods)))
         (arounds (remove-if-not (lambda (m) (equal (%method-qualifiers m) '(:around))) methods)))
    (if (null primaries)
        (apply #'no-applicable-method (%generic-function-of-record record) arguments)
        (let ((inner (%make-method
                      nil nil
                      (lambda (arguments next-methods)
                        (declare (ignore next-methods))
                        (dolist (method befores) (%call-method method arguments nil))
                        (multiple-value-prog1
                            (%call-method (car primaries) arguments (cdr primaries))
                          (dolist (method afters) (%call-method method arguments nil)))))))
          (if arounds
              (%call-method (car arounds) arguments (append (cdr arounds) (list inner)))
              (%call-method inner arguments nil))))))

(defun %dispatch-combined (record arguments)
  (let ((methods (%applicable-methods record arguments)))
    (if (null methods)
        (apply #'no-applicable-method (%generic-function-of-record record) arguments)
        (let* ((cache (%structure-ref record 4))
               (effective (or (gethash methods cache)
                              (setf (gethash methods cache) (%effective-method-function record methods)))))
          (funcall effective arguments)))))

(defgeneric no-applicable-method (generic-function &rest arguments)
  (:documentation "Called when no method of GENERIC-FUNCTION applies to ARGUMENTS."))
(defmethod no-applicable-method ((generic-function t) &rest arguments)
  (error "No method of the generic function ~S applies to the arguments ~S." generic-function arguments))

(defgeneric no-next-method (generic-function method &rest arguments)
  (:documentation "Called when METHOD calls CALL-NEXT-METHOD and there is no next method."))
(defmethod no-next-method ((generic-function t) (method t) &rest arguments)
  (error "The method ~S of ~S has no next method, called with the arguments ~S." method generic-function
         arguments))

(defun invalid-method-error (method format-control &rest arguments)
  "Signals an error that METHOD is not valid in its method combination."
  (error "The method ~S is not valid in its method combination: ~?" method format-control arguments))

(defun method-combination-error (format-control &rest arguments)
  "Signals an error in a method combination."
  (error "Error in a method combination: ~?" format-control arguments))

;;; Slots. Access to a slot that does not exist calls SLOT-MISSING, and the
;;; reading of an unbound slot SLOT-UNBOUND.

(defgeneric slot-missing (class object slot-name operation &optional new-value)
  (:documentation "Called when OBJECT, of CLASS, has no slot SLOT-NAME."))
(defmethod slot-missing ((class t) object slot-name operation &optional new-value)
  (declare (ignore operation new-value))
  (error '%missing-slot :name slot-name :instance object))

(defgeneric slot-unbound (class instance slot-name)
  (:documentation "Called when the slot SLOT-NAME of INSTANCE, of CLASS, is read and unbound."))
(defmethod slot-unbound ((class t) instance slot-name)
  (error 'unbound-slot :name slot-name :instance instance))

(defun %slot-position (instance name)
  "The index of the slot NAME in INSTANCE, or NIL when it has none."
  (and (%instance-p instance)
       (let ((position (position name (%class-slots (%instance-class instance)) :key #'%slot-name)))
         (and position (+ position 1)))))

(defun slot-value (instance name)
  "The value of the slot NAME of INSTANCE."
  (let ((index (%slot-position instance name)))
    (if (null index)
        (values (slot-missing (class-of instance) instance name 'slot-value))
        (let ((value (%object-ref instance index)))
          (if (eq value (%unbound))
              (values (slot-unbound (class-of instance) instance name))
              value)))))

(defun %set-slot-value (instance name value)
  (let ((index (%slot-position instance name)))
    (if (null index)
        (slot-missing (class-of instance) instance name 'setf value)
        (%object-set instance index value))
    value))

(defun slot-boundp (instance name)
  "Whether the slot NAME of INSTANCE is bound."
  (let ((index (%slot-position instance name)))
    (if (null index)
        (and (slot-missing (class-of instance) instance name 'slot-boundp) t)
        (not (eq (%object-ref instance index) (%unbound))))))

(defun slot-makunbound (instance name)
  "Makes the slot NAME of INSTANCE unbound; returns INSTANCE."
  (let ((index (%slot-position instance name)))
    (if (null index)
        (slot-missing (class-of instance) instance name 'slot-makunbound)
        (%object-set instance index (%unbound)))
    instance))
