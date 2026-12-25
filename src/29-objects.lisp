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
  "The location of the slot NAME in INSTANCE: the index of a local slot, the
cell of a shared slot, or NIL when it has none. An instance of an earlier
layout of its class is updated first (CLHS 4.3.6)."
  (and (%instance-p instance)
       ;; The offset, the version and the shared slots are read from the class
       ;; directly, as %CLASS-OFFSET, %CLASS-VERSION and %CLASS-SHARED would, on
       ;; this path of every access.
       (let* ((class (%object-ref instance 0))
              (offset (%object-ref class 9)))
         (when (and (eql offset 2) (not (eql (%object-ref instance 1) (%object-ref class 7))))
           (%update-obsolete-instance instance))
         (let ((position (position name (%class-slots class) :key #'%slot-name)))
           (if position
               (+ position offset)
               (second (assoc name (%object-ref class 10))))))))

(defun %location-value (instance location)
  "The value at LOCATION, an index of INSTANCE or the cell of a shared slot."
  (if (consp location) (car location) (%object-ref instance location)))

(defun %set-location-value (instance location value)
  "Stores VALUE at LOCATION, an index of INSTANCE or the cell of a shared slot."
  (if (consp location) (setf (car location) value) (%object-set instance location value)))

(defun slot-value (instance name)
  "The value of the slot NAME of INSTANCE."
  (let ((location (%slot-position instance name)))
    (if (null location)
        (values (slot-missing (class-of instance) instance name 'slot-value))
        (let ((value (%location-value instance location)))
          (if (eq value (%unbound))
              (values (slot-unbound (class-of instance) instance name))
              value)))))

(defun %set-slot-value (instance name value)
  (let ((location (%slot-position instance name)))
    (if (null location)
        (slot-missing (class-of instance) instance name 'setf value)
        (%set-location-value instance location value))
    value))

(defun slot-boundp (instance name)
  "Whether the slot NAME of INSTANCE is bound."
  (let ((location (%slot-position instance name)))
    (if (null location)
        (and (slot-missing (class-of instance) instance name 'slot-boundp) t)
        (not (eq (%location-value instance location) (%unbound))))))

(defun slot-makunbound (instance name)
  "Makes the slot NAME of INSTANCE unbound; returns INSTANCE."
  (let ((location (%slot-position instance name)))
    (if (null location)
        (slot-missing (class-of instance) instance name 'slot-makunbound)
        (%set-location-value instance location (%unbound)))
    instance))

;;; Changes of class and the redefinition of classes (CLHS 4.3.6, 7.2; plan
;;; decision 2.11). An instance whose set of slots changes is replaced by a new
;;; instance, and made a forwarding object to it, so that its identity is kept.
;;; The replacement never escapes: every reference held is to the instance.

(defun %slot-names (class) (mapcar #'%slot-name (%class-slots class)))

(defun %replacement (instance class old-names)
  "A new instance of CLASS holding the values of the slots of INSTANCE, whose
slots are OLD-NAMES, that CLASS also has."
  (let ((new (allocate-instance class))
        (index 2))
    (dolist (name old-names new)
      (let ((position (position name (%slot-names class))))
        (when position
          (%object-set new (+ position 2) (%object-ref instance index))))
      (setq index (+ index 1)))))

(defun %update-obsolete-instance (instance)
  "Updates INSTANCE, made under an earlier layout of its class, to the current
layout, and calls UPDATE-INSTANCE-FOR-REDEFINED-CLASS."
  (let* ((class (%instance-class instance))
         (old-names (cdr (assoc (%object-ref instance 1) (%class-layouts class))))
         (new-names (%slot-names class))
         (added (remove-if (lambda (name) (member name old-names)) new-names))
         (discarded (remove-if (lambda (name) (member name new-names)) old-names))
         (property-list nil))
    (dolist (name discarded)
      (let ((value (%object-ref instance (+ (position name old-names) 2))))
        (unless (eq value (%unbound))
          (setq property-list (append property-list (list name value))))))
    (%forward-object instance (%replacement instance class old-names))
    (update-instance-for-redefined-class instance added discarded property-list)
    instance))

(defgeneric update-instance-for-redefined-class (instance added-slots discarded-slots property-list
                                                 &rest initargs &key &allow-other-keys)
  (:documentation "Called when INSTANCE is updated to the redefinition of its class: initializes
ADDED-SLOTS. PROPERTY-LIST holds the names and values of the DISCARDED-SLOTS that were bound."))
(defmethod update-instance-for-redefined-class ((instance t) added-slots discarded-slots property-list
                                                &rest initargs)
  (apply #'shared-initialize instance added-slots initargs))

(defgeneric update-instance-for-different-class (previous current &rest initargs &key &allow-other-keys)
  (:documentation "Called by CHANGE-CLASS: initializes the slots of CURRENT that PREVIOUS, a copy
of the instance under its former class, did not have."))
(defmethod update-instance-for-different-class ((previous t) current &rest initargs)
  (let ((old-names (%slot-names (class-of previous))))
    (apply #'shared-initialize current
           (remove-if (lambda (name) (member name old-names)) (%slot-names (class-of current)))
           initargs)))

(defun %check-initargs (class initargs calls)
  "Signals an error unless every key of INITARGS is declared valid (CLHS
7.1.2): an initarg of a slot of CLASS, a keyword parameter of a method
applicable to one of CALLS, each a generic function and its required
arguments, or :ALLOW-OTHER-KEYS. An applicable method with &ALLOW-OTHER-KEYS,
or a true :ALLOW-OTHER-KEYS among INITARGS, declares every key valid."
  (when (oddp (length initargs))
    (%program-error "Odd number of initialization arguments:" initargs))
  (unless (getf initargs :allow-other-keys)
    (let ((valid (cons :allow-other-keys
                       (mapcan (lambda (slot) (copy-list (%slot-initargs slot))) (%class-slots class)))))
      (dolist (call calls)
        (dolist (method (compute-applicable-methods (car call) (cdr call)))
          (multiple-value-bind (keys allow) (function-keywords method)
            (when allow (return-from %check-initargs nil))
            (setq valid (append keys valid)))))
      (do ((tail initargs (cddr tail))) ((null tail))
        (unless (member (car tail) valid)
          (%program-error "Invalid initialization argument" (car tail) 'for (class-name class)))))))

(defgeneric change-class (instance new-class &rest initargs &key &allow-other-keys)
  (:documentation "Changes the class of INSTANCE to NEW-CLASS, a class or its name, keeping its
identity and the values of the slots both classes have."))
(defmethod change-class ((instance t) (new-class symbol) &rest initargs)
  (apply #'change-class instance (find-class new-class) initargs))
(defmethod change-class ((instance t) (new-class t) &rest initargs)
  (unless (and (%instance-p instance) (eql (%class-offset (%instance-class instance)) 2))
    (error 'type-error :datum instance :expected-type 'standard-object))
  (unless (and (%class-p new-class) (eql (%class-offset new-class) 2))
    (error 'type-error :datum new-class :expected-type 'standard-class))
  ;; Brings the instance to the current layout of its class first.
  (%slot-position instance '%none)
  (let* ((old-class (%instance-class instance))
         (old-names (%slot-names old-class))
         (size (+ (length old-names) 2))
         (previous (%allocate-object 127 size size))
         (replacement (%replacement instance new-class old-names)))
    ;; A slot shared in the old class and local in the new keeps its value
    ;; (CLHS 7.2.1).
    (dolist (entry (%class-shared old-class))
      (let ((position (position (first entry) (%slot-names new-class))))
        (when position
          (%object-set replacement (+ position 2) (car (second entry))))))
    (dotimes (index size)
      (%object-set previous index (%object-ref instance index)))
    (%check-initargs new-class initargs
                     (list (list #'update-instance-for-different-class previous replacement)
                           (list #'shared-initialize replacement t)))
    (%forward-object instance replacement)
    (apply #'update-instance-for-different-class previous instance initargs)
    instance))

(defgeneric make-instances-obsolete (class)
  (:documentation "Makes the instances of CLASS, a class or its name, obsolete: each is updated,
by UPDATE-INSTANCE-FOR-REDEFINED-CLASS, on the next access to one of its slots."))
(defmethod make-instances-obsolete ((class symbol))
  (make-instances-obsolete (find-class class))
  class)
(defmethod make-instances-obsolete ((class t))
  (unless (and (%class-p class) (eql (%class-offset class) 2))
    (error 'type-error :datum class :expected-type 'standard-class))
  (%make-class-obsolete class (%slot-names class)))
