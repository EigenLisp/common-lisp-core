;;;; 08-clos.lisp
;;;; Types and a minimal CLOS.
;;;;
;;;; Copyright (c) 2026 The EigenLisp Contributors. MIT License.
;;;;
;;;; Classes, DEFCLASS, MAKE-INSTANCE, SLOT-VALUE, DEFGENERIC and DEFMETHOD
;;;; under standard method combination, with :BEFORE, :AFTER and :AROUND
;;;; methods, CALL-NEXT-METHOD and EQL specializers. There is no metaobject
;;;; protocol: classes, generic functions and methods are structures of Core,
;;;; not instances whose behavior can be specialized.
;;;;
;;;; An instance is an object with the widetag #x7F whose first slot holds its
;;;; class. An instance of a structure class holds its slots after it; an
;;;; instance of a standard class holds the version of its class's layout of
;;;; slots in its second slot, and its slots after that (plan decision 2.11). A
;;;; class is a structure of type CLASS: its name, its direct superclasses, its
;;;; class precedence list, its effective slots, its default initargs, whether
;;;; it is built in, the version of its layout of slots, the earlier layouts as
;;;; an alist of versions and slot names, and the index of the first slot of
;;;; its instances, and its shared slots. Its effective slots are its local
;;;; slots, those of its instances. A redefined standard class is the same class
;;;; object, and its instances are updated on the next access to one of their
;;;; slots.

(defvar *classes* (make-hash-table :test 'eq) "The classes, by name.")

(defun %make-class (name superclasses slots default-initargs built-in)
  (let ((class (%make-structure 'class 10)))
    (%structure-set class 0 name)
    (%structure-set class 1 superclasses)
    (%structure-set class 2 nil)
    (%structure-set class 3 slots)
    (%structure-set class 4 default-initargs)
    (%structure-set class 5 built-in)
    (%structure-set class 6 0)
    (%structure-set class 7 nil)
    (%structure-set class 8 1)
    (%structure-set class 9 nil)
    class))
(defun %class-p (object) (eq (%structure-type object) 'class))
;; The name of CLASS, for Core's own use: CLASS-NAME becomes a standard
;; generic function in 29-objects.lisp (plan decision 2.15).
(defun %class-name (class) (%structure-ref class 0))
(defun class-name (class) (%structure-ref class 0))
(defun (setf class-name) (new-name class)
  "Makes NEW-NAME the name of CLASS (CLHS, CLASS-NAME). The class data kept
under the old name moves to NEW-NAME."
  (let ((old-name (%structure-ref class 0)))
    (unless (eq old-name new-name)
      (dolist (indicator '(%direct-slots %direct-default-initargs %structure-description))
        (let ((value (get old-name indicator class)))
          ;; CLASS itself marks an absent property.
          (unless (eq value class)
            (setf (get new-name indicator) value)
            (remprop old-name indicator)))))
    (%structure-set class 0 new-name)
    new-name))
(defun class-direct-superclasses (class) (%structure-ref class 1))
(defun class-precedence-list (class) (%structure-ref class 2))
(defun %class-slots (class) (%structure-ref class 3))
(defun %class-default-initargs (class) (%structure-ref class 4))
(defun %built-in-class-p (class) (%structure-ref class 5))
(defun %class-version (class) (%structure-ref class 6))
(defun %class-layouts (class) (%structure-ref class 7))
(defun %class-offset (class)
  "The index of the first slot in an instance of CLASS: 2 for a standard class,
whose instances hold the version of its layout before their slots; 1 otherwise."
  (%structure-ref class 8))
(defun %class-shared (class)
  "The shared slots of CLASS (CLHS 7.5.1): a list of (NAME CELL DEFINITION), where
CELL, a cons, holds the value of the slot in its car, and is the same cons in
the class that defines the slot and in the subclasses that inherit it."
  (%structure-ref class 9))
(defun %metaclass-name (class)
  "The name of the class of CLASS: BUILT-IN-CLASS, STRUCTURE-CLASS or
STANDARD-CLASS."
  (cond ((eq (%class-name class) 'standard-object) 'standard-class)
        ((eq (%class-name class) 'structure-object) 'structure-class)
        ((%built-in-class-p class) 'built-in-class)
        ((and (find-class 'structure-object nil)
              (member (find-class 'structure-object) (class-precedence-list class)))
         'structure-class)
        (t 'standard-class)))

(defun find-class (name &optional (errorp t) environment)
  "The class named NAME; NIL or an error when there is none."
  (or (gethash name *classes*)
      (if errorp (error "No class named" name) nil)))
(%set-setf-expander 'find-class
                    (lambda (arguments value) `(%set-find-class ,(car arguments) ,value ,@(cdr arguments))))
(defun %set-find-class (name class &optional errorp environment)
  "Makes CLASS the class named NAME; ERRORP and ENVIRONMENT are evaluated and
ignored, as SETF of FIND-CLASS allows (CLHS, FIND-CLASS)."
  (declare (ignore errorp environment))
  (setf (gethash name *classes*) class))

;;; The class precedence list, by the algorithm of CLHS 4.3.5: a topological
;;; sort of the classes under the local precedence orders, choosing among
;;; candidates the one with a direct subclass rightmost in the list so far.
(defun %compute-class-precedence-list (class)
  (let* ((classes (%superclass-closure class))
         (constraints (mapcan (lambda (c)
                                (let ((order (cons c (class-direct-superclasses c))))
                                  (mapcar #'list order (cdr order))))
                              classes))
         (result nil))
    (loop
      (when (null classes) (return (nreverse result)))
      (let ((candidates (remove-if (lambda (c) (find c constraints :key #'cadr)) classes)))
        (when (null candidates)
          (error "Inconsistent class precedence for" (%class-name class)))
        (let ((chosen (if (null (cdr candidates))
                          (car candidates)
                          (or (dolist (c result nil)
                                (let ((found (find-if (lambda (candidate)
                                                        (member candidate (class-direct-superclasses c)))
                                                      candidates)))
                                  (when found (return found))))
                              (car candidates)))))
          (push chosen result)
          (setq classes (remove chosen classes))
          (setq constraints (remove-if (lambda (pair) (eq (car pair) chosen)) constraints)))))))
(defun %superclass-closure (class)
  (let ((result nil))
    (labels ((walk (c) (unless (member c result) (push c result) (mapc #'walk (class-direct-superclasses c)))))
      (walk class))
    (nreverse result)))

;;; Slot definitions: lists (NAME INITARGS INITFUNCTION ALLOCATION).
(defun %slot-name (slot) (first slot))
(defun %slot-initargs (slot) (second slot))
(defun %slot-initfunction (slot) (third slot))
(defun %slot-allocation (slot) (or (fourth slot) :instance))

;;; The effective slots of a class from its direct slots and those of its
;;; superclasses: each name once, initargs combined, the most specific
;;; initialization form.
(defun %compute-slots (class direct-slots)
  (let ((slots nil))
    (dolist (c (reverse (cdr (class-precedence-list class))))
      (dolist (slot (%class-direct-slots c)) (setq slots (%merge-slot slots slot))))
    (dolist (slot direct-slots) (setq slots (%merge-slot slots slot)))
    slots))
(defun %merge-slot (slots slot)
  (let ((existing (assoc (%slot-name slot) slots)))
    (if existing
        (substitute (list (%slot-name slot)
                          (union (%slot-initargs slot) (%slot-initargs existing))
                          (or (%slot-initfunction slot) (%slot-initfunction existing))
                          (%slot-allocation slot))
                    existing slots :test #'eq)
        (append slots (list slot)))))
(defun %class-direct-slots (class) (get (%class-name class) '%direct-slots))

(defun %forward-referenced-class (name)
  "The class that stands for NAME, a superclass not yet defined: a standard
class without slots, recorded as forward-referenced until DEFCLASS defines
NAME, which then redefines it in place. A class with such a superclass has no
instances (CLHS 4.3.1)."
  (let ((class (%ensure-class name nil nil nil)))
    (setf (get name '%forward-referenced) t)
    class))

(defun %forward-referenced-p (class)
  "Whether CLASS stands for a superclass not yet defined."
  (and (get (%class-name class) '%forward-referenced) t))

(defun %ensure-class (name superclass-names direct-slots default-initargs)
  "Defines or redefines the standard class NAME. A standard class already
named NAME is redefined in place, and so are its subclasses. A superclass not
yet defined is forward-referenced."
  (remprop name '%forward-referenced)
  (let* ((superclasses (mapcar (lambda (superclass)
                                 (or (find-class superclass nil) (%forward-referenced-class superclass)))
                               (or superclass-names '(standard-object))))
         (existing (find-class name nil))
         ;; A class is redefined only when NAME is its proper name (CLHS, DEFCLASS).
         (class (if (and existing (eql (%class-offset existing) 2) (eq (%class-name existing) name))
                    existing
                    (%make-class name superclasses nil nil nil))))
    (%structure-set class 1 superclasses)
    (%structure-set class 8 2)
    (setf (get name '%direct-slots) direct-slots)
    (setf (get name '%direct-default-initargs) default-initargs)
    (%finalize-class class)
    (setf (find-class name) class)
    (when (eq class existing)
      (let ((subclasses nil))
        (maphash (lambda (key subclass)
                   (declare (ignore key))
                   (when (and (not (eq subclass class)) (eql (%class-offset subclass) 2)
                              (member class (class-precedence-list subclass)))
                     (push subclass subclasses)))
                 *classes*)
        (dolist (subclass (sort subclasses #'< :key (lambda (c) (length (class-precedence-list c)))))
          (%finalize-class subclass))))
    class))

(defun %finalize-class (class)
  "Computes the precedence list, the slots and the default initargs of the
standard class CLASS from its definition. When its layout of slots changes, the
earlier layout is recorded under its version, and the version is advanced."
  (let ((name (%class-name class))
        (finalized (class-precedence-list class))
        (old-names (mapcar #'%slot-name (%class-slots class))))
    (%structure-set class 2 (%compute-class-precedence-list class))
    (let ((slots (%compute-slots class (get name '%direct-slots))))
      (%structure-set class 3 (remove :class slots :key #'%slot-allocation))
      (%structure-set class 9 (%shared-slots class (remove :instance slots :key #'%slot-allocation))))
    ;; The direct default initargs of each class in the order of the class
    ;; precedence list, so that the most specific class that defaults an
    ;; initarg gives its value (CLHS 7.1.3).
    (%structure-set class 4 (mapcan (lambda (c) (copy-list (get (%class-name c) '%direct-default-initargs)))
                                    (class-precedence-list class)))
    (unless (or (null finalized) (equal old-names (mapcar #'%slot-name (%class-slots class))))
      (%make-class-obsolete class old-names))
    class))

(defun %shared-slots (class definitions)
  "The shared slots of CLASS, as %CLASS-SHARED lists them, from their effective
DEFINITIONS. A slot that CLASS defines as shared has a cell of its own, made
when it is first defined and kept when CLASS is redefined; one that it inherits
has the cell of the nearest superclass that has it."
  (mapcar (lambda (slot)
            (let* ((name (%slot-name slot))
                   (direct (find name (get (%class-name class) '%direct-slots) :key #'%slot-name))
                   (entry (if (and direct (eq (%slot-allocation direct) :class))
                              (assoc name (%class-shared class))
                              (some (lambda (c) (assoc name (%class-shared c)))
                                    (cdr (class-precedence-list class))))))
              (list name
                    (if entry
                        (second entry)
                        (list (if (%slot-initfunction slot) (funcall (%slot-initfunction slot)) (%unbound))))
                    slot)))
          definitions))

(defun %make-class-obsolete (class old-names)
  "Records OLD-NAMES as the layout of the current version of CLASS, and
advances its version, so that its instances are updated on their next access."
  (%structure-set class 7 (acons (%class-version class) old-names (%class-layouts class)))
  (%structure-set class 6 (+ (%class-version class) 1))
  class)

(defun %define-built-in-class (name superclass-names)
  (let ((class (%make-class name (mapcar #'find-class superclass-names) nil nil t)))
    (%structure-set class 2 (%compute-class-precedence-list class))
    (setf (find-class name) class)))

(%define-built-in-class 't nil)
(dolist (entry '((standard-object t) (structure-object t) (function t) (character t) (symbol t)
                 (sequence t) (number t) (hash-table t) (package t) (stream t) (class standard-object) (readtable t)
                 (generic-function function) (standard-generic-function generic-function) (method standard-object) (method-combination t)
                 (standard-method method) (pathname t) (logical-pathname pathname) (random-state t) (restart t)
                 (built-in-class class) (standard-class class) (structure-class class)
                 (file-stream stream) (string-stream stream) (two-way-stream stream) (synonym-stream stream)
                 (broadcast-stream stream) (concatenated-stream stream) (echo-stream stream)
                 (real number) (rational real) (integer rational) (ratio rational) (fixnum integer) (bignum integer)
                 (float real) (double-float float) (complex number)
                 (list sequence) (cons list) (array t) (vector array sequence) (null symbol list)
                 (keyword symbol) (simple-vector vector) (string vector) (bit-vector vector)))
  (%define-built-in-class (first entry) (rest entry)))

;;; Instances

(defun %instance-p (object) (%class-p (%structure-type object)))
(defun %instance-class (instance) (%object-ref instance 0))

(defun class-of (object)
  "The class of OBJECT."
  (find-class
   (cond ((%instance-p object) (return-from class-of (%instance-class object)))
         ((fixnump object) 'fixnum)
         ((bignump object) 'bignum)
         ((ratiop object) 'ratio)
         ((complexp object) 'complex)
         ((double-float-p object) 'double-float)
         ((characterp object) 'character)
         ((null object) 'null)
         ((keywordp object) 'keyword)
         ((symbolp object) 'symbol)
         ((consp object) 'cons)
         ((stringp object) 'string)
         ((bit-vector-p object) 'bit-vector)
         ((simple-vector-p object) 'simple-vector)
         ((vectorp object) 'vector)
         ((arrayp object) 'array)
         ((functionp object) (if (%generic-function-record object) 'standard-generic-function 'function))
         ((hash-table-p object) 'hash-table)
         ((readtablep object) 'readtable)
         ((packagep object) 'package)
         ((streamp object) (case (%stream-kind object)
                             ((:fd) 'file-stream)
                             ((:string-input :string-output) 'string-stream)
                             ((:two-way) 'two-way-stream)
                             ((:broadcast) 'broadcast-stream)
                             ((:concatenated) 'concatenated-stream)
                             ((:echo) 'echo-stream)
                             ((:synonym) 'synonym-stream)
                             (t 'stream)))
         ((%class-p object) (%metaclass-name object))
         ((eq (%structure-type object) 'method) 'standard-method)
         ((eq (%structure-type object) 'pathname)
          (if (stringp (%structure-ref object 0)) 'logical-pathname 'pathname))
         ((eq (%structure-type object) 'random-state) 'random-state)
         ((eq (%structure-type object) 'restart) 'restart)
         ((%structure-p object) 'structure-object)
         (t 't))))

(defun %slot-index (instance name)
  (unless (%instance-p instance)
    (error "~S has no slot named ~S: it is not an instance of a class with slots." instance name))
  (let ((position (position name (%class-slots (%instance-class instance)) :key #'%slot-name)))
    (if position
        (+ position (%class-offset (%instance-class instance)))
        (error "No slot named" (list name 'in (%class-name (%instance-class instance)))))))

(defun slot-value (instance name)
  (let ((value (%object-ref instance (%slot-index instance name))))
    (if (eq value (%unbound))
        (error "The slot is unbound:" (list name 'in (%class-name (%instance-class instance))))
        value)))
(defun %set-slot-value (instance name value) (%object-set instance (%slot-index instance name) value) value)
(%set-setf-expander 'slot-value
                    (lambda (arguments value) `(%set-slot-value ,@arguments ,value)))
(defun slot-boundp (instance name) (not (eq (%object-ref instance (%slot-index instance name)) (%unbound))))
(defun slot-makunbound (instance name) (%object-set instance (%slot-index instance name) (%unbound)) instance)
(defun slot-exists-p (instance name)
  (and (%instance-p instance)
       (or (find name (%class-slots (%instance-class instance)) :key #'%slot-name)
           (assoc name (%class-shared (%instance-class instance))))
       t))

;;; ALLOCATE-INSTANCE and MAKE-INSTANCE become standard generic functions in
;;; 29-objects.lisp (plan decision 2.15); Core calls %ALLOCATE-INSTANCE and
;;; %MAKE-INSTANCE itself, without dispatch.
(defun allocate-instance (class &rest initargs) (apply #'%allocate-instance class initargs))
(defun %allocate-instance (class &rest initargs)
  "A new instance of CLASS whose slots are unbound."
  (let* ((offset (%class-offset class))
         (size (+ (length (%class-slots class)) offset))
         (instance (%allocate-object 127 size size)))
    (%object-set instance 0 class)
    (when (eql offset 2) (%object-set instance 1 (%class-version class)))
    (do ((index offset (+ index 1))) ((eql index size) instance)
      (%object-set instance index (%unbound)))))

;;; Types

(defun deftype-expander (name) (get name '%type-expander))
(defun %deftype-lambda-list (lambda-list)
  "LAMBDA-LIST with * as the default of each optional and keyword parameter
that has none (CLHS, DEFTYPE)."
  (let ((state nil))
    (if (cdr (last lambda-list))
        lambda-list
        (mapcar (lambda (parameter)
                  (cond ((member parameter lambda-list-keywords)
                         (setq state parameter)
                         parameter)
                        ((and (member state '(&optional &key)) (symbolp parameter))
                         (list parameter '(quote *)))
                        ((and (member state '(&optional &key)) (consp parameter) (null (cdr parameter)))
                         (list (car parameter) '(quote *)))
                        (t parameter)))
                lambda-list))))


(defmacro deftype (name lambda-list &body body)
  "Defines the type NAME as an abbreviation for the type that BODY returns."
  `(eval-when (:compile-toplevel :load-toplevel :execute)
     (setf (get ',name '%type-expander)
           ,(%macro-expander name (%deftype-lambda-list lambda-list) body))
     ',name))
(%wrap-definer 'deftype (lambda (form) (%record-form (second form) 'type (%body-documentation (cdddr form)))))

(defun typep (object type &optional environment)
  "True when OBJECT is of TYPE, a type specifier or a class."
  (when (%class-p type)
    (return-from typep (and (member type (class-precedence-list (class-of object))) t)))
  ;; A symbol that names a class, and is not defined by DEFTYPE, denotes the
  ;; class (CLHS 4.3.7): membership in the precedence list of the class of
  ;; OBJECT decides, before the cases of the standard type specifiers.
  (when (and (symbolp type) (not (deftype-expander type)))
    (let ((class (find-class type nil)))
      (when class
        (return-from typep (and (member class (class-precedence-list (class-of object))) t)))))
  (let ((name (if (consp type) (car type) type))
        (arguments (if (consp type) (cdr type) nil)))
    (case name
      ((cons)
       (and (consp object)
            (or (null arguments) (eq (car arguments) '*) (typep (car object) (car arguments)))
            (or (null (cdr arguments)) (eq (cadr arguments) '*) (typep (cdr object) (cadr arguments)))))
      ((t) t)
      ((nil) nil)
      ((and) (every (lambda (type) (typep object type)) arguments))
      ((or) (some (lambda (type) (typep object type)) arguments))
      ((not) (not (typep object (car arguments))))
      ((member) (and (member object arguments) t))
      ((eql) (eql object (car arguments)))
      ((satisfies) (and (funcall (car arguments) object) t))
      ((atom) (atom object))
      ((boolean) (or (eq object t) (eq object nil)))
      ((bit) (or (eql object 0) (eql object 1)))
      ((integer) (and (integerp object) (%in-range-p object arguments)))
      ((float double-float single-float short-float long-float)
       (and (double-float-p object) (%in-range-p object arguments)))
      ((real) (and (realp object) (%in-range-p object arguments)))
      ((rational) (and (rationalp object) (%in-range-p object arguments)))
      ((ratio) (ratiop object))
      ((mod) (and (integerp object) (<= 0 object) (< object (car arguments))))
      ((unsigned-byte)
       (and (integerp object) (<= 0 object)
            (or (null arguments) (eq (car arguments) '*) (< object (ash 1 (car arguments))))))
      ((signed-byte)
       (and (integerp object)
            (or (null arguments) (eq (car arguments) '*)
                (let ((limit (ash 1 (- (car arguments) 1)))) (and (<= (- limit) object) (< object limit))))))
      ((array simple-array vector simple-vector string simple-string base-string simple-base-string
        bit-vector simple-bit-vector)
       (%array-type-p object name arguments))
      ((base-char) (characterp object))
      ((standard-char) (and (characterp object) (standard-char-p object)))
      ((extended-char) nil)
      ((complex)
       (and (complexp object)
            (or (null arguments) (eq (car arguments) '*)
                (let ((part (upgraded-complex-part-type (car arguments))))
                  (and (typep (realpart object) part) (typep (imagpart object) part))))))
      ;; A list type specifier of FUNCTION or VALUES is not for TYPEP (CLHS, TYPEP).
      ((function values)
       (if (or arguments (eq name 'values))
           (error "~S is not a type specifier for TYPEP." type)
           (functionp object)))
      ((compiled-function) (functionp object))
      (t (let ((expander (deftype-expander name)))
           (cond (expander (typep object (funcall expander (if (consp type) type (list type)) nil)))
                 ((find-class name nil)
                  (and (member (find-class name) (class-precedence-list (class-of object))) t))
                 ((eq (%structure-type object) name) t)
                 (t (error "Unknown type specifier:" type))))))))

(defun %array-type-p (object name arguments)
  "Whether OBJECT is of the array type NAME with ARGUMENTS: its element type,
as upgraded, and its dimensions, or for the vector types its size."
  (and (arrayp object)
       (let ((simple (member name '(simple-array simple-vector simple-string simple-base-string
                                    simple-bit-vector)))
             (element (case name
                        ((string simple-string base-string simple-base-string) 'character)
                        ((bit-vector simple-bit-vector) 'bit)
                        ((simple-vector) t)
                        (t (if arguments (first arguments) '*))))
             (dimensions (case name
                           ((array simple-array) (if (cdr arguments) (second arguments) '*))
                           ((vector) (list (if (cdr arguments) (second arguments) '*)))
                           (t (list (if arguments (first arguments) '*))))))
         (and (or (not simple) (%simple-array-p object))
              ;; A string is a vector of characters or of the type NIL (plan
              ;; decision 2.13).
              (cond ((eq element '*) t)
                    ((member name '(string simple-string))
                     (member (array-element-type object) '(character nil)))
                    (t (equal (upgraded-array-element-type element) (array-element-type object))))
              (%dimensions-match-p (array-dimensions object) dimensions)))))

(defun %dimensions-match-p (actual specified)
  (cond ((eq specified '*) t)
        ((integerp specified) (= specified (length actual)))
        (t (and (= (length actual) (length specified))
                (every (lambda (a s) (or (eq s '*) (eql a s))) actual specified)))))

(defun %in-range-p (number arguments)
  (let ((low (if arguments (first arguments) '*))
        (high (if (cdr arguments) (second arguments) '*)))
    (and (cond ((eq low '*) t) ((consp low) (> number (car low))) (t (>= number low)))
         (cond ((eq high '*) t) ((consp high) (< number (car high))) (t (<= number high))))))

(defun type-of (object)
  (let ((name (%class-name (class-of object))))
    (case name
      ;; An integer is of the most specific of the standard integer types
      ;; that hold it, as in other implementations.
      ((fixnum bignum integer)
       (cond ((member object '(0 1)) 'bit)
             ((and (> object 0) (<= object most-positive-fixnum)) (list 'integer 0 most-positive-fixnum))
             ((> object most-positive-fixnum) (list 'integer (+ most-positive-fixnum 1)))
             (t name)))
      ((null) 'null)
      ((keyword) 'keyword)
      ((symbol) (if (eq object t) 'boolean name))
      ((character) (if (standard-char-p object) 'standard-char name))
      ((string vector bit-vector array simple-vector)
       (list (if (%simple-array-p object) 'simple-array 'array)
             (array-element-type object) (array-dimensions object)))
      ((structure-object) (%structure-type object))
      ;; A class without a proper name is its own type specifier.
      (t (let ((class (class-of object)))
           (if (and name (eq (find-class name nil) class)) name class))))))

(defun upgraded-complex-part-type (typespec &optional environment)
  "The type of the parts of the most specialized complex that can hold parts of
TYPESPEC: NIL for the empty type, DOUBLE-FLOAT for a subtype of FLOAT,
RATIONAL for a subtype of RATIONAL, and REAL otherwise, so that a subtype has
a subtype as its upgraded type (CLHS, UPGRADED-COMPLEX-PART-TYPE)."
  (declare (ignore environment))
  (cond ((subtypep typespec nil) nil)
        ((subtypep typespec 'float) 'double-float)
        ((subtypep typespec 'rational) 'rational)
        (t 'real)))

(defun subtypep (type-1 type-2 &optional environment)
  "Whether TYPE-1 is a subtype of TYPE-2, and whether that was determined;
determined only when both name classes, or TYPE-2 is T."
  (cond ((eq type-2 t) (values t t))
        ((equal type-1 type-2) (values t t))
        ((and (symbolp type-1) (symbolp type-2) (find-class type-1 nil) (find-class type-2 nil))
         (values (and (member (find-class type-2) (class-precedence-list (find-class type-1))) t) t))
        (t (values nil nil))))

(defmacro typecase (key &rest clauses)
  (let ((value (gensym "KEY")))
    `(let ((,value ,key))
       (cond ,@(mapcar (lambda (clause)
                         ;; A clause without forms gives NIL.
                         (if (member (car clause) '(t otherwise))
                             `(t nil ,@(cdr clause))
                             `((typep ,value ',(car clause)) nil ,@(cdr clause))))
                       clauses)))))
(defmacro etypecase (key &rest clauses)
  "As TYPECASE, but when no clause matches, signals a TYPE-ERROR (CLHS, ETYPECASE)."
  (let ((value (gensym "KEY")))
    `(let ((,value ,key))
       (typecase ,value ,@clauses
         (t (error 'type-error :datum ,value :expected-type '(or ,@(mapcar #'car clauses))))))))

;;; Generic functions

;;; A generic function is a closure that dispatches through its record, a
;;; structure of type GENERIC-FUNCTION: its name, its lambda list, its methods
;;; and the number of its required parameters.
(defvar *generic-functions* (make-hash-table :test 'equal))
(defvar *generic-function-records* nil "Pairs of a generic function and its record.")

(defun %generic-function-record (function)
  (cdr (assoc function *generic-function-records* :test #'eq)))

(defun %required-count (lambda-list)
  (or (position-if (lambda (x) (member x *lambda-list-keywords*)) lambda-list) (length lambda-list)))

(defun %fdefinition (name)
  (if (consp name) (get (cadr name) 'setf-function) (and (fboundp name) (symbol-function name))))
(defun %set-fdefinition (name function)
  (if (consp name) (%set-setf-function (cadr name) function) (fset name function)))

(defun %standard-name-p (name)
  "True when the function NAME is named by a symbol of COMMON-LISP."
  (eq (symbol-package (if (consp name) (cadr name) name)) (find-package "COMMON-LISP")))

(defvar *%argument-precedence-orders* (make-hash-table :test 'eq)
  "For a generic function record, the positions of its required parameters in
the order of its argument precedence order, when that differs from theirs.")

(defun %argument-precedence-positions (lambda-list order)
  "The positions in LAMBDA-LIST of the required parameters in ORDER, or NIL
when ORDER is NIL; an error unless ORDER is a permutation of them (CLHS,
DEFGENERIC)."
  (when order
    (let ((required (subseq lambda-list 0 (%required-count lambda-list))))
      (unless (and (= (length order) (length required))
                   (every (lambda (parameter) (member parameter order)) required))
        (%program-error "The argument precedence order is not a permutation of the required parameters:"
                        order))
      (mapcar (lambda (parameter) (position parameter required)) order))))

(defun ensure-generic-function (name &key (lambda-list nil lambda-list-p) argument-precedence-order
                                          declare documentation environment
                                          (generic-function-class 'standard-generic-function)
                                          (method-class 'standard-method) method-combination)
  "The generic function NAME, made when it does not exist, with the options
given (CLHS, ENSURE-GENERIC-FUNCTION). An ordinary function, macro or special
operator of that name is an error, except while Core is built (plan decision
2.17). The
METHOD-COMBINATION of Core is a list of the name of a method combination and
its arguments."
  (declare (ignore declare environment))
  (unless (or (eq generic-function-class 'standard-generic-function)
              (eq generic-function-class (find-class 'standard-generic-function nil)))
    (error "ENSURE-GENERIC-FUNCTION: Core has no generic function class ~S" generic-function-class))
  (unless (or (eq method-class 'standard-method) (eq method-class (find-class 'standard-method nil)))
    (error "ENSURE-GENERIC-FUNCTION: Core has no method class ~S" method-class))
  (let ((record (gethash name *generic-functions*)))
    ;; A record whose function is no longer the definition of NAME, after
    ;; FMAKUNBOUND, is forgotten.
    (when (and record (not (eq (%fdefinition name) (%generic-function-of-record record))))
      (remhash name *generic-functions*)
      (setq record nil))
    (if record
        (when lambda-list-p
          ;; The lambda lists of methods are known once 29-objects is loaded.
          (dolist (method (and (boundp '*%method-information*) (%generic-function-methods record)))
            (let ((method-lambda-list (cdr (gethash method *%method-information*))))
              (when method-lambda-list (%check-congruence name lambda-list method-lambda-list))))
          (%structure-set record 1 lambda-list))
        (setq record (%make-generic-function-record name lambda-list)))
    (let ((positions (%argument-precedence-positions (%structure-ref record 1) argument-precedence-order)))
      (if positions
          (setf (gethash record *%argument-precedence-orders*) positions)
          (remhash record *%argument-precedence-orders*)))
    (when method-combination (%set-generic-function-combination name method-combination))
    (let ((function (%fdefinition name)))
      ;; Found under the name, as DOCUMENTATION of NAME and FUNCTION finds it.
      (when documentation (setf (documentation name 'function) documentation))
      function)))

(defvar *%standard-functions-become-generic* t
  "True while Core is built, when a function of the standard that Core defines as
an ordinary function may become the primary method of a generic function of
the same name; false in the image (plan decision 2.17).")

(defun %make-generic-function-record (name lambda-list)
  "The record of a new generic function NAME, which becomes its definition."
  (let ((existing (and (fboundp name) (%fdefinition name)))
        (record (%make-structure 'generic-function 5)))
    (when (and (symbolp name) (or (get name (quote %macro-function)) (%special-form-p name)))
      (%program-error "Not a generic function, but a macro or a special operator:" name))
    (when (and existing (not (and *%standard-functions-become-generic* (%standard-name-p name))))
      (%program-error "Not a generic function, but an ordinary function:" name))
    ;; An existing function of unknown lambda list takes any arguments.
    (when (and existing (null lambda-list)) (setq lambda-list '(&rest arguments)))
    (%structure-set record 0 name)
    (%structure-set record 1 lambda-list)
    (%structure-set record 2 nil)
    (%structure-set record 3 nil)
    (%structure-set record 4 nil)
    (when existing
      (%add-method record (%make-method nil
                                        (make-list (%required-count lambda-list)
                                                   :initial-element (find-class t))
                                        (lambda (arguments next-methods)
                                          (apply existing arguments)))))
    (let ((function (lambda (&rest arguments) (%dispatch record arguments))))
      (push (cons function record) *generic-function-records*)
      (%set-fdefinition name function)
      (setf (gethash name *generic-functions*) record))))

(defun %generic-function-methods (record) (%structure-ref record 2))

;;; Methods: structures of type METHOD holding the qualifiers, the
;;; specializers (classes, or lists (EQL object)) and the method function, a
;;; function of the arguments and the list of next methods.
(defun %make-method (qualifiers specializers function)
  (let ((method (%make-structure 'method 3)))
    (%structure-set method 0 qualifiers)
    (%structure-set method 1 specializers)
    (%structure-set method 2 function)
    method))
(defun %method-qualifiers (method) (%structure-ref method 0))
(defun %method-specializers (method) (%structure-ref method 1))
(defun %method-function (method) (%structure-ref method 2))

(defun %add-method (record method)
  (%structure-set record 2
                  (cons method
                        (remove-if (lambda (m)
                                     (and (equal (%method-qualifiers m) (%method-qualifiers method))
                                          (equal (%method-specializers m) (%method-specializers method))))
                                   (%generic-function-methods record))))
  method)

(defun %specializer-matches-p (specializer argument)
  (if (consp specializer)
      (eql argument (cadr specializer))
      (member specializer (class-precedence-list (class-of argument)))))

;;; True when method A is more specific than method B for the classes of the
;;; arguments.
(defun %more-specific-p (a b arguments)
  (loop
        (let ((sa (pop a)) (sb (pop b)) (argument (pop arguments)))
          (cond ((null sa) (return nil))
                ((eq sa sb))
                ((consp sa) (return t))
                ((consp sb) (return nil))
                (t (let ((cpl (class-precedence-list (class-of argument))))
                     (return (< (position sa cpl) (position sb cpl)))))))))

(defun %check-generic-arguments (record arguments methods)
  "Checks the ARGUMENTS of a call to the generic function of RECORD against
its lambda list and the applicable METHODS; 29-objects.lisp defines it."
  (declare (ignore record arguments methods))
  nil)

(defun %applicable-methods (record arguments)
  (let ((required (%required-count (%structure-ref record 1))))
    (when (< (length arguments) required)
      (%program-error "Too few arguments to the generic function" (%structure-ref record 0)))
    (let* ((required-arguments (subseq arguments 0 required))
           (methods
            (sort (remove-if-not (lambda (method)
                                   (every #'%specializer-matches-p (%method-specializers method) required-arguments))
                                 (%generic-function-methods record))
                  ;; In the argument precedence order of the generic function.
                  (let ((positions (gethash record *%argument-precedence-orders*)))
                    (flet ((ordered (list) (if positions (mapcar (lambda (i) (nth i list)) positions) list)))
                      (lambda (a b) (%more-specific-p (ordered (%method-specializers a)) (ordered (%method-specializers b))
                                                      (ordered required-arguments))))))))
      (%check-generic-arguments record arguments methods)
      methods)))

(defun %call-method (method arguments next-methods)
  (funcall (%method-function method) arguments next-methods))

;;; Standard method combination.
(defun %dispatch (record arguments)
  (if (%structure-ref record 3)
      (%dispatch-combined record arguments)
      (%dispatch-standard record arguments)))
(defun %dispatch-standard (record arguments)
  (let* ((methods (%applicable-methods record arguments))
         (primaries (remove-if-not (lambda (m) (null (%method-qualifiers m))) methods))
         (befores (remove-if-not (lambda (m) (equal (%method-qualifiers m) '(:before))) methods))
         (afters (reverse (remove-if-not (lambda (m) (equal (%method-qualifiers m) '(:after))) methods)))
         (arounds (remove-if-not (lambda (m) (equal (%method-qualifiers m) '(:around))) methods)))
    (when (null primaries)
      (error "No applicable method of the generic function" (list (%structure-ref record 0) arguments)))
    (let ((inner (%make-method
                  nil nil
                  (lambda (arguments next-methods)
                    (dolist (method befores) (%call-method method arguments nil))
                    (multiple-value-prog1
                        (%call-method (car primaries) arguments (cdr primaries))
                      (dolist (method afters) (%call-method method arguments nil)))))))
      (if arounds
          (%call-method (car arounds) arguments (append (cdr arounds) (list inner)))
          (%call-method inner arguments nil)))))

(defun %call-next-method (arguments original next-methods)
  "Calls the first of NEXT-METHODS with ARGUMENTS, or with ORIGINAL, the
arguments of the method, when ARGUMENTS is NIL. New arguments must give the
same ordered set of applicable methods as the original ones (CLHS 7.6.6.1.2,
CALL-NEXT-METHOD)."
  (when (and arguments next-methods (boundp '*%method-information*))
    (let* ((information (gethash (car next-methods) *%method-information*))
           (record (and information (car information) (%generic-function-record (car information)))))
      (when (and record
                 (not (equal (%applicable-methods record arguments) (%applicable-methods record original))))
        (error "CALL-NEXT-METHOD: the arguments ~S give other applicable methods than ~S." arguments original))))
  (if next-methods
      (%call-method (car next-methods) (or arguments original) (cdr next-methods))
      (error "No next method")))

;;; The parts of a DEFMETHOD form: qualifiers, the specialized lambda list and
;;; the body.
(defun %parse-defmethod (parts)
  (let ((qualifiers nil))
    (loop (if (listp (car parts)) (return) (push (pop parts) qualifiers)))
    (values (nreverse qualifiers) (car parts) (cdr parts))))

(defun %specializer-form (specializer)
  (cond ((and (consp specializer) (eq (car specializer) 'eql)) `(list 'eql ,(cadr specializer)))
        (t `(find-class ',specializer))))

(defun %method-lambda-list (lambda-list)
  "The lambda list of a method function: without specializers, and with
&ALLOW-OTHER-KEYS when it has &KEY."
  (let ((plain (mapcar (lambda (p) (if (and (consp p) (< (position p lambda-list) (%required-count lambda-list)))
                                       (car p)
                                       p))
                       lambda-list)))
    (if (and (member '&key plain) (not (member '&allow-other-keys plain)))
        (append plain '(&allow-other-keys))
        plain)))

(defmacro defmethod (name &rest parts)
  (multiple-value-bind (qualifiers lambda-list body) (%parse-defmethod parts)
    (let* ((required (subseq lambda-list 0 (%required-count lambda-list)))
           (specializers (mapcar (lambda (p) (if (consp p) (cadr p) t)) required))
           (arguments (gensym "ARGUMENTS"))
           (next (gensym "NEXT"))
           (parsed (%parse-body body t))
           (block-name (if (consp name) (cadr name) name)))
      `(progn
         (unless (gethash ',name *generic-functions*)
           (ensure-generic-function ',name :lambda-list ',(%method-lambda-list lambda-list)))
         (%add-method
          (gethash ',name *generic-functions*)
          (%make-method ',qualifiers (list ,@(mapcar #'%specializer-form specializers))
                        (lambda (,arguments ,next)
                          (flet ((call-next-method (&rest arguments)
                                   (%call-next-method arguments ,arguments ,next))
                                 (next-method-p () (not (null ,next))))
                            (apply (lambda ,(%method-lambda-list lambda-list)
                                     ,@(first parsed)
                                     (block ,block-name ,@(third parsed)))
                                   ,arguments)))))
         ',name))))

(defmacro defgeneric (name lambda-list &rest options)
  `(progn (ensure-generic-function ',name :lambda-list ',lambda-list
                                   :argument-precedence-order ',(cdr (assoc :argument-precedence-order options)))
          (%set-generic-function-combination ',name ',(cdr (assoc :method-combination options)))
          ,@(mapcar (lambda (option) `(defmethod ,name ,@(cdr option)))
                    (remove-if-not (lambda (option) (eq (car option) :method)) options))
          (%fdefinition ',name)))
(%wrap-definer 'defgeneric (lambda (form) (%record-form (second form) 'function (%option-documentation (cdddr form)))))

;;; Method combination (CLHS 7.6.6). A generic function whose record names a
;;; method combination other than STANDARD, in slot 3, is called through its
;;; effective method: the form that the function of the combination makes from
;;; the applicable methods, compiled with CALL-METHOD and MAKE-METHOD and kept
;;; for each list of applicable methods.

(defvar *method-combinations* (make-hash-table :test 'eq)
  "The method combinations: functions of a generic function, its applicable
methods, most specific first, and the arguments of the combination, which
return the effective method form.")

(defun method-qualifiers (method)
  "The qualifiers of METHOD."
  (%method-qualifiers method))

(defun %set-generic-function-combination (name combination)
  (let ((record (gethash name *generic-functions*)))
    (%structure-set record 3 (if (or (null combination) (eq (car combination) 'standard)) nil combination))
    (%structure-set record 4 (make-hash-table :test 'equal))))

(defun %generic-function-of-record (record)
  (car (rassoc record *generic-function-records* :test #'eq)))

(defun %dispatch-combined (record arguments)
  (let* ((methods (%applicable-methods record arguments))
         (cache (%structure-ref record 4))
         (effective (or (gethash methods cache)
                        (setf (gethash methods cache) (%effective-method-function record methods)))))
    (funcall effective arguments)))

(defun %effective-method-function (record methods)
  (let* ((combination (%structure-ref record 3))
         (function (or (gethash (car combination) *method-combinations*)
                       (error "No method combination named ~S." (car combination))))
         (form (funcall function (%generic-function-of-record record) methods (cdr combination))))
    (compile nil `(lambda (%arguments)
                    (macrolet ((call-method (method &optional next-methods)
                                 (%call-method-form method next-methods)))
                      ,form)))))

(defun %call-method-form (method next-methods)
  `(%call-method ,(%method-designator-form method) %arguments
                 (list ,@(mapcar #'%method-designator-form next-methods))))

(defun %method-designator-form (designator)
  (if (and (consp designator) (eq (car designator) 'make-method))
      `(%make-method nil nil (lambda (%arguments %next) ,(cadr designator)))
      `',designator))

(defun %qualifier-pattern-match-p (pattern qualifiers)
  "Whether QUALIFIERS match PATTERN, in which * matches anything (CLHS
DEFINE-METHOD-COMBINATION)."
  (cond ((eq pattern '*) t)
        ((and (null pattern) (null qualifiers)) t)
        ((and (consp pattern) (consp qualifiers))
         (and (or (eq (car pattern) '*) (equal (car pattern) (car qualifiers)))
              (%qualifier-pattern-match-p (cdr pattern) (cdr qualifiers))))
        (t nil)))

;;; The methods of METHODS in each group of GROUPS, a list of pairs of a list
;;; of qualifier patterns or a predicate, and the options :ORDER and :REQUIRED
;;; with their values; each method goes to the first group it matches.
(defun %method-groups (methods groups name)
  (let ((result (make-list (length groups))))
    (dolist (method methods)
      (let ((index (position-if (lambda (group)
                                  (let ((test (car group)))
                                    (if (functionp test)
                                        (funcall test (%method-qualifiers method))
                                        (some (lambda (pattern)
                                                (%qualifier-pattern-match-p pattern (%method-qualifiers method)))
                                              test))))
                                groups)))
        (unless index
          (error "The method with the qualifiers ~S matches no group of the method combination ~S."
                 (%method-qualifiers method) name))
        (push method (nth index result))))
    (mapcar (lambda (members group)
              (let ((members (nreverse members)) (options (cdr group)))
                (when (and (getf options :required) (null members))
                  (error "The method combination ~S requires a method in each of its required groups." name))
                (if (eq (getf options :order :most-specific-first) :most-specific-last)
                    (reverse members)
                    members)))
            result groups)))

(defun %define-method-combination (name function)
  (setf (gethash name *method-combinations*) function)
  name)

(defmacro define-method-combination (name &rest arguments)
  "Defines the method combination NAME, in its short form, with options, or in
its long form, with a lambda list and method group specifiers (CLHS,
DEFINE-METHOD-COMBINATION)."
  (if (or (null arguments) (keywordp (car arguments)))
      (%short-method-combination name arguments)
      (%long-method-combination name (first arguments) (second arguments) (cddr arguments))))
(%wrap-definer 'define-method-combination
               (lambda (form)
                 (%record-form (second form) 'method-combination
                               (if (or (null (cddr form)) (keywordp (third form)))
                                   (getf (cddr form) :documentation)
                                   (%body-documentation
                                    (%skip-options (cdr (cdddr form)) '(:arguments :generic-function)))))))

(defun %short-method-combination (name options)
  `(%define-method-combination
    ',name
    (lambda (generic-function methods arguments)
      (%short-combination-form ',name ',(getf options :operator name)
                               ',(getf options :identity-with-one-argument) methods arguments))))

(defun %short-combination-form (name operator identity methods arguments)
  "The effective method form of the short-form combination NAME: OPERATOR of
the primary methods, which have the qualifier NAME, within the :AROUND methods."
  (let* ((order (if arguments (car arguments) :most-specific-first))
         (groups (%method-groups methods (list (list (list '(:around))) (list (list (list name)))) name))
         (arounds (first groups))
         (primaries (if (eq order :most-specific-last) (reverse (second groups)) (second groups))))
    (when (null primaries)
      (error "No primary method of the method combination ~S." name))
    (let ((form (if (and identity (null (cdr primaries)))
                    (list 'call-method (car primaries))
                    (cons operator (mapcar (lambda (method) (list 'call-method method)) primaries)))))
      (if arounds
          (list 'call-method (car arounds) (append (cdr arounds) (list (list 'make-method form))))
          form))))

(defun %long-method-combination (name lambda-list groups body)
  (let ((arguments-option nil) (generic-function-option nil))
    (loop (cond ((and (consp (car body)) (eq (car (car body)) :arguments))
                 (setq arguments-option (cdr (pop body))))
                ((and (consp (car body)) (eq (car (car body)) :generic-function))
                 (setq generic-function-option (cadr (pop body))))
                (t (return))))
    (let ((group-variables (mapcar #'car groups))
          (group-tests (mapcar (lambda (group)
                                 (let ((items (cdr group)) (tests nil))
                                   (loop (when (or (null items) (keywordp (car items))) (return))
                                         (push (pop items) tests))
                                   (setq tests (nreverse tests))
                                   (let ((options nil))
                                     (do ((tail items (cddr tail))) ((null tail))
                                       (push (list 'quote (car tail)) options)
                                       (push (cadr tail) options))
                                     `(list ,(if (and (= (length tests) 1) (car tests) (symbolp (car tests))
                                                      (not (eq (car tests) '*)))
                                                 (list 'function (car tests))
                                                 (list 'quote tests))
                                            ,@(nreverse options)))))
                               groups)))
      `(%define-method-combination
        ',name
        (lambda (%generic-function %methods %options)
          (declare (ignorable %generic-function))
          (apply (lambda ,lambda-list
                   (destructuring-bind ,group-variables
                       (%method-groups %methods (list ,@group-tests) ',name)
                     (let (,@(when generic-function-option `((,generic-function-option %generic-function))))
                       ,(if arguments-option
                            ;; Each variable of the :ARGUMENTS lambda list is
                            ;; bound, while BODY makes the effective method
                            ;; form, to a form that the effective method
                            ;; evaluates to the argument (CLHS 7.6.6.4): its
                            ;; own name, bound in the form by that lambda list.
                            (let ((variables (%lambda-list-variables arguments-option)))
                              `(list 'apply
                                     (list 'lambda ',(%arguments-lambda-list arguments-option)
                                           '(declare (ignorable ,@variables))
                                           (let ,(mapcar (lambda (variable) `(,variable ',variable)) variables)
                                             ,@body))
                                     (list '%combination-arguments '%arguments
                                           (%required-count (%structure-ref (%generic-function-record
                                                                             %generic-function)
                                                                            1))
                                           ,(%required-count arguments-option))))
                            `(let () ,@body)))))
                 %options))))))

(defun %lambda-list-variables (lambda-list)
  "The variables that LAMBDA-LIST, an ordinary lambda list, binds, its
supplied-p parameters included."
  (let ((variables nil))
    (dolist (parameter lambda-list (nreverse variables))
      (cond ((member parameter lambda-list-keywords))
            ((symbolp parameter) (push parameter variables))
            (t (let ((variable (car parameter)))
                 (push (if (consp variable) (cadr variable) variable) variables)
                 (when (cddr parameter) (push (caddr parameter) variables))))))))

(defun %combination-arguments (arguments required wanted)
  "ARGUMENTS, of a generic function of REQUIRED required parameters, as the
arguments of an :ARGUMENTS lambda list of WANTED required parameters: its
excess required parameters receive NIL, and the excess required arguments are
dropped (CLHS 7.6.6.4)."
  (let ((head (subseq arguments 0 (min required (length arguments))))
        (tail (nthcdr required arguments)))
    (append (if (< required wanted)
                (append head (make-list (- wanted required)))
                (subseq head 0 wanted))
            tail)))

(defun %arguments-lambda-list (lambda-list)
  "LAMBDA-LIST of the :ARGUMENTS option, which ignores arguments beyond those
it names."
  (cond ((and (member '&key lambda-list) (not (member '&allow-other-keys lambda-list)))
         (append lambda-list (list '&allow-other-keys)))
        ((intersection lambda-list '(&rest &key &body)) lambda-list)
        (t (append lambda-list (list '&rest (gensym "IGNORE"))))))

(define-method-combination + :identity-with-one-argument t)
(define-method-combination and :identity-with-one-argument t)
(define-method-combination append :identity-with-one-argument nil)
(define-method-combination list :identity-with-one-argument nil)
(define-method-combination max :identity-with-one-argument t)
(define-method-combination min :identity-with-one-argument t)
(define-method-combination nconc :identity-with-one-argument t)
(define-method-combination or :identity-with-one-argument t)
(define-method-combination progn :identity-with-one-argument t)

;;; Methods by their qualifiers and specializers

(defun find-method (generic-function qualifiers specializers &optional (errorp t))
  "The method of GENERIC-FUNCTION with QUALIFIERS and SPECIALIZERS, classes or
lists (EQL object); NIL, or an error when ERRORP is true, when it has none."
  (let ((record (%generic-function-record generic-function)))
    (unless record (error 'type-error :datum generic-function :expected-type 'generic-function))
    (unless (= (length specializers) (%required-count (%structure-ref record 1)))
      (error "FIND-METHOD: ~S specializers for a generic function of ~S required parameters."
             (length specializers) (%required-count (%structure-ref record 1))))
    (or (find-if (lambda (method)
                   (and (equal (%method-qualifiers method) qualifiers)
                        (= (length (%method-specializers method)) (length specializers))
                        (every (lambda (a b) (if (consp a) (and (consp b) (eql (cadr a) (cadr b))) (eq a b)))
                               (%method-specializers method) specializers)))
                 (%generic-function-methods record))
        (and errorp (error "No method of ~S with the qualifiers ~S and the specializers ~S."
                           (%structure-ref record 0) qualifiers specializers)))))

(defun remove-method (generic-function method)
  "Removes METHOD from GENERIC-FUNCTION; returns GENERIC-FUNCTION."
  (let ((record (%generic-function-record generic-function)))
    (%structure-set record 2 (remove method (%generic-function-methods record)))
    (when (%structure-ref record 4) (clrhash (%structure-ref record 4)))
    ;; The method no longer belongs to GENERIC-FUNCTION (CLHS, REMOVE-METHOD).
    (when (boundp '*%method-information*)
      (let ((information (gethash method *%method-information*)))
        (when (and information (eq (car information) generic-function))
          (setf (car information) nil))))
    generic-function))

;;; Classes

(defun %slot-specification (specification class-name)
  "The slot definition form and the accessor methods of a slot specifier."
  (let* ((specification (if (consp specification) specification (list specification)))
         (name (car specification))
         (options (cdr specification))
         (initargs nil) (initform nil) (initform-p nil) (methods nil) (allocation :instance))
    (do ((tail options (cddr tail)))
        ((null tail))
      (let ((option (car tail)) (value (cadr tail)))
        (case option
          ((:initarg) (push value initargs))
          ((:initform) (setq initform value) (setq initform-p t))
          ((:reader) (push `(defmethod ,value ((object ,class-name)) (slot-value object ',name)) methods))
          ((:writer) (push `(defmethod ,value (new-value (object ,class-name))
                              (setf (slot-value object ',name) new-value))
                           methods))
          ((:accessor)
           (push `(defmethod ,value ((object ,class-name)) (slot-value object ',name)) methods)
           (push `(defmethod (setf ,value) (new-value (object ,class-name))
                    (setf (slot-value object ',name) new-value))
                 methods))
          ((:allocation) (setq allocation value))
          ((:type :documentation) nil)
          (t (error "Unsupported slot option:" option)))))
    (values `(list ',name ',(nreverse initargs) ,(if initform-p `(lambda () ,initform) nil) ',allocation)
            (nreverse methods))))

(defun %class-definition-problem (slots options)
  "A list of a message and an object for the first of what CLHS, DEFCLASS
forbids in SLOTS and OPTIONS, or NIL: a slot named twice, an option of a slot or
of the class given twice where it may be given once, an initarg defaulted
twice, and an unknown option. DEFCLASS signals it as a PROGRAM-ERROR when its
expansion is evaluated."
  (block problem
    (let ((names nil))
      (dolist (slot slots)
        (let ((name (if (consp slot) (car slot) slot)) (seen nil))
          (when (member name names) (return-from problem (list "DEFCLASS: the slot is named twice:" name)))
          (push name names)
          (when (consp slot)
            (do ((rest (cdr slot) (cddr rest))) ((null rest))
              (let ((option (car rest)))
                (unless (member option '(:initform :initarg :reader :writer :accessor :allocation :type :documentation))
                  (return-from problem (list "DEFCLASS: unknown slot option:" option)))
                (when (and (member option '(:initform :allocation :type :documentation)) (member option seen))
                  (return-from problem (list "DEFCLASS: the slot option is given twice:" option)))
                (push option seen)))))))
    (let ((seen nil))
      (dolist (option options)
        (let ((key (if (consp option) (car option) option)))
          (unless (member key '(:default-initargs :documentation :metaclass))
            (return-from problem (list "DEFCLASS: unknown class option:" key)))
          (when (member key seen) (return-from problem (list "DEFCLASS: the class option is given twice:" key)))
          (push key seen)
          (when (eq key :default-initargs)
            (do ((rest (cdr option) (cddr rest)) (keys nil (cons (car rest) keys))) ((null rest))
              (when (member (car rest) keys)
                (return-from problem (list "DEFCLASS: the initarg is defaulted twice:" (car rest)))))))))
    nil))

(defmacro defclass (name superclasses slots &rest options)
  "Defines the class NAME."
  (let ((problem (%class-definition-problem slots options)))
    (when problem
      (return-from defclass `(%program-error ,(first problem) ',(second problem)))))
  (let ((slot-forms nil) (methods nil))
    (dolist (slot slots)
      (multiple-value-bind (form slot-methods) (%slot-specification slot name)
        (push form slot-forms)
        (setq methods (append methods slot-methods))))
    (let ((default-initargs (cdr (assoc :default-initargs options))))
      `(progn
         (eval-when (:compile-toplevel :load-toplevel :execute)
           (%ensure-class ',name ',superclasses (list ,@(nreverse slot-forms))
                          (list ,@(%default-initarg-forms default-initargs))))
         ,@methods
         (find-class ',name)))))
(%wrap-definer 'defclass (lambda (form) (%record-form (second form) 'type (%option-documentation (cdr (cdddr form))))))
(defun %default-initarg-forms (initargs)
  (if (null initargs)
      nil
      (list* `',(car initargs) `(lambda () ,(cadr initargs)) (%default-initarg-forms (cddr initargs)))))

(defun subst (new old tree &key key test)
  (cond ((%test test old (%key key tree)) new)
        ((consp tree) (cons (subst new old (car tree) :key key :test test)
                            (subst new old (cdr tree) :key key :test test)))
        (t tree)))

;;; Initialization

(defun %check-initarg-list (initargs)
  "Signals a PROGRAM-ERROR unless INITARGS is a property list of symbols."
  (do ((tail initargs (cddr tail)))
      ((null tail) initargs)
    (unless (and (consp tail) (consp (cdr tail)) (symbolp (car tail)))
      (error 'program-error))))

(defun %initialize-slots (instance initargs slot-names)
  "Initializes the slots of INSTANCE from INITARGS, in which the leftmost
initarg of a slot gives its value (CLHS 7.1.4), and the slots of SLOT-NAMES
that are unbound from their initforms."
  (%check-initarg-list initargs)
  (dolist (slot (append (%class-slots (%instance-class instance))
                        (mapcar #'third (%class-shared (%instance-class instance))))
                instance)
    (let* ((name (%slot-name slot))
           (tail (do ((tail initargs (cddr tail)))
                     ((or (null tail) (member (car tail) (%slot-initargs slot))) tail))))
      (cond (tail (setf (slot-value instance name) (cadr tail)))
            ((and (not (slot-boundp instance name)) (%slot-initfunction slot)
                  (or (eq slot-names t) (member name slot-names)))
             (setf (slot-value instance name) (funcall (%slot-initfunction slot))))))))

(defgeneric shared-initialize (instance slot-names &rest initargs &key &allow-other-keys))
(defmethod shared-initialize ((instance t) slot-names &rest initargs)
  (%initialize-slots instance initargs slot-names))
(defgeneric initialize-instance (instance &rest initargs &key &allow-other-keys))
(defmethod initialize-instance ((instance t) &rest initargs)
  (apply #'shared-initialize instance t initargs))
(defgeneric reinitialize-instance (instance &rest initargs &key &allow-other-keys))
(defmethod reinitialize-instance ((instance t) &rest initargs)
  (when (fboundp '%check-initargs)
    (%check-initargs (class-of instance) initargs
                     (list (list #'reinitialize-instance instance) (list #'shared-initialize instance nil))))
  (apply #'shared-initialize instance nil initargs))

;;; The initargs with the default initargs of CLASS that INITARGS do not give.
(defun %defaulted-initargs (class initargs)
  (let ((result (copy-list initargs)) (defaults (%class-default-initargs class)))
    (do ((tail defaults (cddr tail)))
        ((null tail) result)
      (when (eq (getf result (car tail) '%none) '%none)
        (setq result (append result (list (car tail) (funcall (cadr tail)))))))))

(defun make-instance (class &rest initargs) (apply #'%make-instance class initargs))
(defun %make-instance (class &rest initargs)
  "Makes and initializes an instance of CLASS, a class or its name."
  (let ((class (if (symbolp class) (find-class class) class)))
    (when (%built-in-class-p class) (error "Cannot make an instance of the built-in class" (%class-name class)))
    ;; A class with a superclass not yet defined is not finalized (CLHS 4.3.1).
    (when (some #'%forward-referenced-p (class-precedence-list class))
      (error "Cannot make an instance of ~S: a superclass is not yet defined." (%class-name class)))
    (let ((initargs (%defaulted-initargs class initargs)))
      (let ((instance (%allocate-instance class)))
        (when (fboundp '%check-initargs)
          (%check-initargs class initargs
                           (list (list #'allocate-instance class) (list #'initialize-instance instance)
                                 (list #'shared-initialize instance t))))
        (apply #'initialize-instance instance initargs)
        instance))))

;;; Slots by name, as variables

(defmacro with-slots (slots instance &body body)
  (let ((object (gensym "INSTANCE")))
    `(let ((,object ,instance))
       (symbol-macrolet ,(mapcar (lambda (slot)
                                   (if (consp slot)
                                       `(,(car slot) (slot-value ,object ',(cadr slot)))
                                       `(,slot (slot-value ,object ',slot))))
                                 slots)
         ,@body))))

(defmacro with-accessors (accessors instance &body body)
  (let ((object (gensym "INSTANCE")))
    `(let ((,object ,instance))
       (symbol-macrolet ,(mapcar (lambda (entry) `(,(car entry) (,(cadr entry) ,object))) accessors)
         ,@body))))

;;; Printing

;;; Weak pointers and the identity of objects (plan decision 2.18). A weak
;;; pointer is an object with the widetag #xFF whose one word, its referent,
;;; the collector does not scan but updates, to the unbound marker when the
;;; referent did not survive (VLM draft 0, 3.6).

(defun %make-weak-pointer (object)
  "A weak pointer to OBJECT."
  (let ((pointer (%allocate-object 255 0 1)))
    (%object-set pointer 0 object)
    pointer))

(defun %weak-pointer-value (pointer)
  "The referent of the weak POINTER and true, or NIL and false when the
referent was collected."
  (let ((value (%object-ref pointer 0)))
    (if (eq value (%unbound)) (values nil nil) (values value t))))

;;; A table of EQ keys held weakly: a cons whose cdr is a list of entries, each
;;; a weak pointer to a key and its value. The entries of collected keys are
;;; removed as the table is searched.

(defun %make-weak-table ()
  "A new, empty table of EQ keys held weakly."
  (list :weak-table))

(defun %weak-table-entry (table key)
  "The entry of KEY in TABLE, or NIL; entries of collected keys are removed."
  (let ((previous table))
    (loop (let ((entry (cadr previous)))
            (when (null entry) (return nil))
            (multiple-value-bind (referent alive) (%weak-pointer-value (car entry))
              (cond ((not alive) (setf (cdr previous) (cddr previous)))
                    ((eq referent key) (return entry))
                    (t (setq previous (cdr previous)))))))))

(defun %weak-table-get (table key)
  "The value of KEY in TABLE and true, or NIL and false."
  (let ((entry (%weak-table-entry table key)))
    (if entry (values (cdr entry) t) (values nil nil))))

(defun %weak-table-set (table key value)
  "Stores VALUE as the value of KEY in TABLE; returns VALUE."
  (let ((entry (%weak-table-entry table key)))
    (if entry
        (setf (cdr entry) value)
        (push (cons (%make-weak-pointer key) value) (cdr table)))
    value))

(defvar *%identities* (%make-weak-table)
  "The serial numbers of the objects whose identity has been printed.")
(defvar *%next-identity* 1 "The serial number of the next object to be identified.")

(defun %object-identity (object)
  "The serial number of OBJECT, the same for as long as it lives."
  (multiple-value-bind (identity found) (%weak-table-get *%identities* object)
    (if found
        identity
        (prog1 (%weak-table-set *%identities* object *%next-identity*)
          (setq *%next-identity* (+ *%next-identity* 1))))))

(defmacro print-unreadable-object ((object stream &key type identity) &body body)
  "Writes OBJECT to STREAM as #<...>: its type when TYPE is true, the output of
BODY, and its identity when IDENTITY is true (CLHS, PRINT-UNREADABLE-OBJECT)."
  `(%print-unreadable ,object ,stream ,type ,identity ,(if body `(lambda () ,@body) nil)))
(defun %print-unreadable (object stream type identity function)
  "Writes OBJECT to STREAM as PRINT-UNREADABLE-OBJECT does: #<, its type when
TYPE is true, the output of FUNCTION when there is one, its identity when
IDENTITY is true, and >. Signals PRINT-NOT-READABLE when *PRINT-READABLY* is
true."
  (when *print-readably* (error 'print-not-readable :object object))
  (let ((stream (%output-stream stream)))
    (write-string "#<" stream)
    ;; The type is followed by a space, even when the body prints nothing,
    ;; except that with an identity and no body, one space separates them.
    (when type
      (let ((*print-escape* t)) (prin1 (%class-name (class-of object)) stream))
      (unless (and identity (null function)) (write-char #\Space stream)))
    (when function (funcall function))
    ;; The identity follows a space, even when nothing precedes it.
    (when identity
      (write-string " {" stream)
      (write-string (%decimal-string (%object-identity object)) stream)
      (write-char #\} stream))
    (write-string ">" stream)
    nil))

(defgeneric print-object (object stream))
(defmethod print-object ((object t) stream)
  "Writes OBJECT, for which no more specific method is defined, as #<, the
name of its class and its identity, and >, so that two objects of the same
class are told apart; the standard leaves the form to the implementation
(CLHS, PRINT-OBJECT)."
  (print-unreadable-object (object stream :type t :identity t))
  object)


(defun %print-instance-hook (object stream)
  (when (%instance-p object) (print-object object stream) t))
(setq *print-object-hook* #'%print-instance-hook)


;;; Structures (CLHS, DEFSTRUCT)
;;;
;;; A structure defined without :TYPE is an instance of a class named by the
;;; structure, whose class precedence list ends in STRUCTURE-OBJECT, so that
;;; CLASS-OF, TYPEP, FIND-CLASS and PRINT-OBJECT treat it as they treat other
;;; instances. A structure defined with :TYPE is a list or a vector.
;;;
;;; The description of a structure is kept on the property list of its name,
;;; at compile time too, for :INCLUDE: a property list with :SLOTS, the slot
;;; descriptions (NAME INITFORM TYPE READ-ONLY), all included slots first;
;;; :TYPE, NIL, LIST or VECTOR; and :LAYOUT, the elements of a typed structure
;;; in order, each :PAD, :NAME or the name of a slot.

(defun %structure-description (name) (get name '%structure-description))
(defun %structure-class-p (class)
  "True when CLASS was defined by DEFSTRUCT without :TYPE."
  (let ((description (%structure-description (%class-name class))))
    (and description (null (getf description :type)))))

(defun %parse-slot-description (description)
  "The slot description (NAME INITFORM TYPE READ-ONLY) of DESCRIPTION."
  (if (consp description)
      (list (first description) (second description)
            (getf (cddr description) :type t) (getf (cddr description) :read-only))
      (list description nil t nil)))

(defun %slot-description-override (slot overrides)
  "SLOT, as an :INCLUDE option of a structure OVERRIDES it."
  (let ((override (find (first slot) overrides :key (lambda (o) (if (consp o) (car o) o)))))
    (if override
        (let ((parsed (%parse-slot-description override)))
          (list (first slot)
                (if (and (consp override) (cdr override)) (second parsed) (second slot))
                (if (and (consp override) (member :type (cddr override))) (third parsed) (third slot))
                (or (fourth parsed) (fourth slot))))
        slot)))

(defun %structure-layout (name include own-slots type named offset)
  "The layout of a typed structure NAME: that of the structure INCLUDE, OFFSET
unused elements, (:NAME NAME) when NAMED, and the names of OWN-SLOTS. An
included structure keeps its own name in its part (CLHS, DEFSTRUCT)."
  (and type
       (append (getf (%structure-description include) :layout)
               (make-list (or offset 0) :initial-element :pad)
               (if named (list (list :name name)) nil)
               (mapcar #'first own-slots))))

(defun %define-structure (name include included-slots own-slots type named offset &optional (element-type t))
  "Records the description of the structure NAME, and makes its class when it
has no TYPE. A structure of type VECTOR is a vector of ELEMENT-TYPE."
  (let ((layout (%structure-layout name include own-slots type named offset)))
    (setf (get name '%structure-description)
          (list :slots (append included-slots own-slots) :type type :named (or (null type) named)
                :layout layout :element-type element-type))
    (unless type
      (let ((class (%make-class name (list (find-class (or include 'structure-object))) nil nil nil)))
        (%structure-set class 2 (%compute-class-precedence-list class))
        (%structure-set class 3 (mapcar (lambda (slot) (list (first slot) nil nil))
                                        (getf (%structure-description name) :slots)))
        (setf (find-class name) class)))
    name))

(defun %structure-slot-index (name slot)
  "The index of SLOT in a structure NAME: in the record of an instance, after
its class, or in the list or vector of a typed structure."
  (let ((description (%structure-description name)))
    (if (getf description :type)
        (position slot (getf description :layout))
        (+ 1 (position slot (getf description :slots) :key #'first)))))

(defun %check-structure (object name)
  "Signals a TYPE-ERROR unless OBJECT is a structure of type NAME: of the class
NAME, or of a class that includes it. The class and its precedence list are
compared directly, without TYPEP, on this path of every accessor."
  (unless (and (%instance-p object)
               (let ((class (%instance-class object)))
                 (or (eq (%class-name class) name)
                     (member name (class-precedence-list class) :key #'%class-name))))
    (error 'type-error :datum object :expected-type name)))

(defun %structure-slot-value (object name index)
  (%check-structure object name)
  (%object-ref object index))
(defun %set-structure-slot-value (object name index value)
  (%check-structure object name)
  (%object-set object index value)
  value)

(defun %make-structure-instance (name values)
  "A structure NAME, without :TYPE, whose slots hold VALUES."
  (let* ((class (find-class name))
         (count (length values))
         (instance (%allocate-object 127 (+ count 1) (+ count 1))))
    (%object-set instance 0 class)
    (let ((index 1))
      (dolist (value values instance)
        (%object-set instance index value)
        (setq index (+ index 1))))))

(defun %make-typed-structure (name values)
  "A typed structure NAME, as a list or a vector, whose slots hold VALUES."
  (let* ((description (%structure-description name))
         (slot-names (mapcar #'first (getf description :slots)))
         (layout (getf description :layout)))
    (flet ((element (entry)
             (if (consp entry) (second entry) (nth (position entry slot-names) values))))
      (if (eq (getf description :type) 'list)
          (mapcar (lambda (entry) (if (eq entry :pad) nil (element entry))) layout)
          ;; A vector of the element type of the structure, whose unused
          ;; elements keep the initial value of a new vector.
          (let ((vector (make-array (length layout) :element-type (getf description :element-type)))
                (index 0))
            (dolist (entry layout vector)
              (unless (eq entry :pad) (setf (aref vector index) (element entry)))
              (setq index (+ index 1))))))))

(defun copy-structure (structure)
  "A new structure of the type of STRUCTURE whose slots hold the same values."
  (unless (and (%instance-p structure) (%structure-class-p (class-of structure)))
    (error 'type-error :datum structure :expected-type 'structure-object))
  (let* ((size (length (%class-slots (class-of structure))))
         (copy (%allocate-object 127 (+ size 1) (+ size 1))))
    (dotimes (index (+ size 1) copy)
      (%object-set copy index (%object-ref structure index)))))

(defmethod print-object ((object structure-object) stream)
  "Writes OBJECT as #S(name key value ...), in which each key and its value
count as one element under *PRINT-LENGTH*, as SBCL 2.2.9, ECL 21.2.1 and
CLISP 2.49.93 do."
  (write-string "#S(" stream)
  (prin1 (%class-name (class-of object)) stream)
  (let ((index 1))
    (dolist (slot (%class-slots (class-of object)))
      (write-char #\Space stream)
      (when (and (%print-length) (>= (- index 1) (%print-length)))
        (write-string "..." stream)
        (return))
      (prin1 (%make-keyword (symbol-name (%slot-name slot))) stream)
      (write-char #\Space stream)
      (prin1 (%object-ref object index) stream)
      (setq index (+ index 1))))
  (write-string ")" stream)
  object)

;;; The variable of a parameter of a lambda list.
(defun %parameter-variable (parameter)
  (cond ((symbolp parameter) parameter)
        ((consp (car parameter)) (cadr (car parameter)))
        (t (car parameter))))

(defun %boa-lambda-list (lambda-list slots)
  "LAMBDA-LIST, a lambda list of a constructor by order of arguments, with the
initial forms of SLOTS as the defaults of its optional and keyword parameters
that have none (CLHS 3.4.6)."
  (let ((state :required))
    (mapcar (lambda (parameter)
              (cond ((member parameter lambda-list-keywords) (setq state parameter) parameter)
                    ((and (member state '(&optional &key))
                          (or (symbolp parameter) (null (cdr parameter))))
                     (let ((slot (assoc (%parameter-variable parameter) slots)))
                       (if slot
                           (list (if (symbolp parameter) parameter (car parameter)) (second slot))
                           parameter)))
                    (t parameter)))
            lambda-list)))

(defun %structure-constructor (name constructor slots make)
  "The definition of the constructor CONSTRUCTOR, (NAME) or (NAME LAMBDA-LIST),
of a structure with SLOTS; MAKE names the function that builds the structure."
  (if (cdr constructor)
      (let* ((lambda-list (%boa-lambda-list (second constructor) slots))
             (variables (mapcar #'%parameter-variable
                                (remove-if (lambda (p) (member p lambda-list-keywords)) lambda-list))))
        `(defun ,(first constructor) ,lambda-list
           (,make ',name (list ,@(mapcar (lambda (slot)
                                            (if (member (first slot) variables) (first slot) (second slot)))
                                          slots)))))
      ;; Each keyword parameter binds a variable of its own, not the slot
      ;; name, which may name a special variable, a constant or a keyword.
      (let ((pairs (mapcar (lambda (slot) (cons slot (gensym (symbol-name (first slot))))) slots)))
        `(defun ,(first constructor) (&key ,@(mapcar (lambda (pair)
                                                        (list (list (%make-keyword (symbol-name (first (car pair))))
                                                                    (cdr pair))
                                                              (second (car pair))))
                                                      pairs))
           (,make ',name (list ,@(mapcar #'cdr pairs)))))))

(defun %structure-option (options keyword)
  "The option KEYWORD of OPTIONS, as a list (KEYWORD ARGUMENT ...), or NIL."
  (find-if (lambda (option) (eq (if (consp option) (car option) option) keyword)) options))

(defun %structure-accessor-definitions (name type slots layout conc-name)
  "The definitions of the accessors of the SLOTS of a structure NAME, with
their SETF expanders unless a slot is read-only."
  (let ((index 0))
    (mapcan (lambda (slot)
              (let* ((accessor (if conc-name
                                   (intern (concatenate 'string conc-name (symbol-name (first slot))))
                                   (first slot)))
                     (position (if type (position (first slot) layout) (+ index 1))))
                (setq index (+ index 1))
                (list (case type
                        ((nil) `(defun ,accessor (object) (%structure-slot-value object ',name ,position)))
                        ((list) `(defun ,accessor (object) (nth ,position object)))
                        (t `(defun ,accessor (object) (aref object ,position))))
                      (if (fourth slot)
                          `(%put-value ',accessor 'setf-expander nil)
                          `(eval-when (:compile-toplevel :load-toplevel :execute)
                             (%set-setf-expander
                              ',accessor
                              (lambda (arguments value)
                                ,(case type
                                   ((nil) `(list '%set-structure-slot-value (car arguments) '',name ,position value))
                                   ((list) `(list 'setf (list 'nth ,position (car arguments)) value))
                                   (t `(list 'setf (list 'aref (car arguments) ,position) value))))))))))
            slots)))

(defmacro defstruct (name-and-options &rest slot-descriptions)
  "Defines a structure type, its constructors, accessors, predicate and copier."
  (let* ((name (if (consp name-and-options) (car name-and-options) name-and-options))
         (options (if (consp name-and-options) (cdr name-and-options) nil))
         (slot-descriptions (if (stringp (car slot-descriptions)) (cdr slot-descriptions) slot-descriptions))
         (string-name (symbol-name name))
         (conc-option (%structure-option options :conc-name))
         (conc-name (cond ((null conc-option) (concatenate 'string string-name "-"))
                          ;; No prefix: the accessors are named by the slot names themselves.
                          ((or (atom conc-option) (null (cdr conc-option)) (null (second conc-option))) nil)
                          (t (string (second conc-option)))))
         (type-option (%structure-option options :type))
         (type (and type-option (if (consp (second type-option)) 'vector (second type-option))))
         (element-type (if (and type-option (consp (second type-option))) (second (second type-option)) t))
         (named (and (%structure-option options :named) t))
         (offset (second (%structure-option options :initial-offset)))
         (include-option (%structure-option options :include))
         (include (and (consp include-option) (second include-option)))
         (included-slots (and include
                              (mapcar (lambda (slot) (%slot-description-override slot (cddr include-option)))
                                      (getf (%structure-description include) :slots))))
         (own-slots (mapcar #'%parse-slot-description slot-descriptions))
         (slots (append included-slots own-slots))
         (layout (%structure-layout name include own-slots type named offset))
         (default-constructor (list (intern (concatenate 'string "MAKE-" string-name))))
         (constructor-options (remove-if-not (lambda (option)
                                               (eq (if (consp option) (car option) option) :constructor))
                                             options))
         (constructors (if (null constructor-options)
                           (list default-constructor)
                           (mapcan (lambda (option)
                                     (cond ((or (atom option) (null (cdr option))) (list default-constructor))
                                           ((null (second option)) nil)
                                           (t (list (cdr option)))))
                                   constructor-options)))
         (copier-option (%structure-option options :copier))
         ;; (:COPIER) and (:PREDICATE) without an argument name the defaults
         ;; (CLHS, DEFSTRUCT).
         (copier (cond ((and (consp copier-option) (cdr copier-option)) (second copier-option))
                       (t (intern (concatenate 'string "COPY-" string-name)))))
         (predicate-option (%structure-option options :predicate))
         (predicate (cond ((and type (not named)) nil)
                          ((and (consp predicate-option) (cdr predicate-option)) (second predicate-option))
                          (t (intern (concatenate 'string string-name "-P")))))
         (print-function (%structure-option options :print-function))
         (print-object (%structure-option options :print-object))
         (make (if type '%make-typed-structure '%make-structure-instance))
         (name-position (position-if (lambda (entry) (and (consp entry) (eq (second entry) name))) layout)))
    ;; A predicate needs a name to test, and a name needs an element type that
    ;; holds a symbol (CLHS, DEFSTRUCT).
    (when (and type (not named) (consp predicate-option) (cdr predicate-option) (second predicate-option))
      (error "DEFSTRUCT ~S: the option :PREDICATE needs :NAMED with :TYPE." name))
    (when (and named (eq type 'vector) (not (subtypep 'symbol element-type)))
      (error "DEFSTRUCT ~S: a vector of ~S cannot hold the name." name element-type))
    ;; A copier and a predicate that are named explicitly as NIL are not
    ;; defined: (:COPIER NIL) and (:PREDICATE NIL).
    (when (and (consp copier-option) (cdr copier-option) (null (second copier-option))) (setq copier nil))
    (when (and (consp predicate-option) (cdr predicate-option) (null (second predicate-option)))
      (setq predicate nil))
    `(progn
       (eval-when (:compile-toplevel :load-toplevel :execute)
         (%define-structure ',name ',include ',included-slots ',own-slots ',type ,named ',offset
                            ',element-type))
       ,@(%structure-accessor-definitions name type slots layout conc-name)
       ,@(mapcar (lambda (constructor) (%structure-constructor name constructor slots make)) constructors)
       ,@(let ((keyword-constructor (find-if (lambda (constructor) (null (cdr constructor))) constructors)))
           (when (and keyword-constructor (null type))
             (list `(setf (get ',name '%keyword-constructor) ',(first keyword-constructor)))))
       ,@(when predicate
           (list (case type
                   ((nil) `(defun ,predicate (object) (typep object ',name)))
                   ((list) `(defun ,predicate (object)
                              (and (listp object) (> (length object) ,name-position)
                                   (eq (nth ,name-position object) ',name))))
                   (t `(defun ,predicate (object)
                         (and (vectorp object) (> (length object) ,name-position)
                              (eq (aref object ,name-position) ',name)))))))
       ,@(when copier
           (list (case type
                   ((nil) `(defun ,copier (structure)
                             (%check-structure structure ',name)
                             (copy-structure structure)))
                   ((list) `(defun ,copier (structure) (copy-list structure)))
                   (t `(defun ,copier (structure) (copy-seq structure))))))
       ,@(when (and (null type) (consp print-function) (cdr print-function))
           (list `(defmethod print-object ((object ,name) stream)
                    (funcall (function ,(second print-function)) object stream 0)
                    object)))
       ,@(when (and (null type) (consp print-object) (cdr print-object))
           (list `(defmethod print-object ((object ,name) stream)
                    (funcall (function ,(second print-object)) object stream)
                    object)))
       ',name)))
(%wrap-definer 'defstruct
               (lambda (form)
                 (let ((name (if (consp (second form)) (car (second form)) (second form))))
                   (append (%record-form name 'structure (third form)) (%record-form name 'type (third form))))))
