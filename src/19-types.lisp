;;;; 19-types.lisp
;;;; SUBTYPEP (CLHS 4.2, SUBTYPEP).
;;;;
;;;; Copyright (c) 2026 The EigenLisp Contributors. MIT License.
;;;;
;;;; 08-clos.lisp defines a SUBTYPEP for the boot that decides only between the
;;;; names of classes. This file, loaded last, replaces it. Both type
;;;; specifiers are first normalized: types defined by DEFTYPE are expanded;
;;;; classes become their names; the integer types FIXNUM, BIT, MOD,
;;;; SIGNED-BYTE and UNSIGNED-BYTE become ranges of INTEGER; the float types
;;;; become DOUBLE-FLOAT, the only float type of Core; and the array types
;;;; become (ARRAY ...) or (SIMPLE-ARRAY ...). The relation is then decided
;;;; for the combinations of AND, OR, NOT, MEMBER and EQL, for numeric ranges,
;;;; array types, CONS types and classes. When it cannot be decided, the second
;;;; value is NIL, as the standard permits.

;;; Normalization

(defun %float-type-name-p (name) (member name '(float double-float single-float short-float long-float)))

(defun %normalize-type (type)
  (let* ((type (if (%class-p type)
                   (let ((name (%class-name type)))
                     (if (and name (eq (find-class name nil) type)) name type))
                   type))
         ;; Core compiles every function it makes: COMPILED-FUNCTION is FUNCTION.
         (type (if (eq type 'compiled-function) 'function (%expand-type type)))
         (name (if (consp type) (car type) type))
         (arguments (if (consp type) (cdr type) nil)))
    (flet ((size () (if (or (null arguments) (eq (car arguments) '*)) nil (car arguments))))
      (cond ((eq name 'fixnum) (list 'integer most-negative-fixnum most-positive-fixnum))
            ((eq name 'bignum)
             (list 'or (list 'integer '* (- most-negative-fixnum 1)) (list 'integer (+ most-positive-fixnum 1) '*)))
            ((eq name 'bit) '(integer 0 1))
            ((eq name 'mod) (list 'integer 0 (- (car arguments) 1)))
            ((eq name 'unsigned-byte) (list 'integer 0 (if (size) (- (ash 1 (size)) 1) '*)))
            ((eq name 'signed-byte)
             (if (size)
                 (list 'integer (- (ash 1 (- (size) 1))) (- (ash 1 (- (size) 1)) 1))
                 'integer))
            ((eq name 'boolean) '(member nil t))
            ((eq name 'atom) '(not cons))
            ((eq name 'eql) (list 'member (car arguments)))
            ((member name '(base-char standard-char)) (if (eq name 'standard-char) 'standard-char 'character))
            ((eq name 'extended-char) nil)
            ((%float-type-name-p name) (cons 'double-float arguments))
            ((member name '(array simple-array vector simple-vector string simple-string base-string
                            simple-base-string bit-vector simple-bit-vector))
             (%normalize-array-type name arguments))
            ((member name '(and or not))
             (%simplify-combination name (mapcar #'%normalize-type arguments)))
            ((eq name 'cons) (%normalize-cons-type arguments))
            ;; A complex type is that of its upgraded part type (CLHS, COMPLEX).
            ((eq name 'complex)
             (if (or (null arguments) (eq (car arguments) '*))
                 'complex
                 (list 'complex (upgraded-complex-part-type (car arguments)))))
            ((and (eq name 'integer) arguments)
             ;; Exclusive bounds of integers become inclusive.
             (let ((low (first arguments)) (high (if (cdr arguments) (second arguments) '*)))
               (list 'integer
                     (if (consp low) (+ (car low) 1) low)
                     (if (consp high) (- (car high) 1) high))))
            (t type)))))

;;; Combinations and conses

(defun %simplify-combination (name arguments)
  "The type (NAME . ARGUMENTS), ARGUMENTS normalized, without the empty
combinations: (AND) is T, (OR) is NIL, and (NOT T) and (NOT NIL) are NIL and T."
  (cond ((and (eq name 'and) (null arguments)) t)
        ((and (eq name 'or) (null arguments)) nil)
        ((and (member name '(and or)) (null (cdr arguments))) (car arguments))
        ((and (eq name 'not) (eq (car arguments) t)) nil)
        ((and (eq name 'not) (null (car arguments))) t)
        (t (cons name arguments))))

(defun %normalize-cons-type (arguments)
  "(CONS car-type cdr-type), both normalized, with * as T; NIL, the empty type,
when either part is empty; the class CONS when both are T."
  (flet ((part (rest) (if (or (null rest) (eq (car rest) '*)) t (%normalize-type (car rest)))))
    (let ((car-type (part arguments)) (cdr-type (part (cdr arguments))))
      (cond ((or (null car-type) (null cdr-type)) nil)
            ((and (eq car-type t) (eq cdr-type t)) 'cons)
            (t (list 'cons car-type cdr-type))))))

(defun %normalize-array-type (name arguments)
  "(ARRAY element-type dimensions) or (SIMPLE-ARRAY ...) for the array type NAME."
  (let ((simple (member name '(simple-array simple-vector simple-string simple-base-string simple-bit-vector)))
        (element (case name
                   ((string simple-string base-string simple-base-string) 'character)
                   ((bit-vector simple-bit-vector) 'bit)
                   ((simple-vector) t)
                   (t (if arguments (first arguments) '*))))
        (dimensions (case name
                      ((array simple-array) (if (cdr arguments) (second arguments) '*))
                      ((vector) (list (if (cdr arguments) (second arguments) '*)))
                      (t (list (if arguments (first arguments) '*))))))
    (let ((dimensions (if (integerp dimensions) (make-list dimensions :initial-element '*) dimensions))
          (kind (if simple 'simple-array 'array)))
      (if (member name '(string simple-string))
          ;; A string is a vector of characters or of the type NIL (plan
          ;; decision 2.13).
          (list 'or (list kind 'character dimensions) (list kind nil dimensions))
          (list kind (if (eq element '*) '* (upgraded-array-element-type element)) dimensions)))))

;;; Numeric ranges

(defparameter *numeric-kinds* '(integer rational real double-float)
  "The kinds of numeric range types.")

(defun %numeric-range (type)
  "The kind and bounds of TYPE, a numeric type, or NIL."
  (let ((name (if (consp type) (car type) type))
        (arguments (if (consp type) (cdr type) nil)))
    (when (member name '(integer rational real double-float ratio number))
      (list (if (eq name 'number) 'number name)
            (if arguments (first arguments) '*)
            (if (cdr arguments) (second arguments) '*)))))

(defun %kind-subtype-p (a b)
  "Whether every number of the kind A is of the kind B."
  (or (eq a b) (eq b 'number)
      (and (eq b 'real) (member a '(integer rational double-float ratio)))
      (and (eq b 'rational) (member a '(integer ratio)))))

(defun %bound-value (bound) (if (consp bound) (car bound) bound))

(defun %low-within-p (low-a low-b)
  "Whether the lower bound LOW-A is not below LOW-B."
  (cond ((eq low-b '*) t)
        ((eq low-a '*) nil)
        ((< (%bound-value low-a) (%bound-value low-b)) nil)
        ((> (%bound-value low-a) (%bound-value low-b)) t)
        (t (or (consp low-a) (not (consp low-b))))))

(defun %high-within-p (high-a high-b)
  "Whether the upper bound HIGH-A is not above HIGH-B."
  (cond ((eq high-b '*) t)
        ((eq high-a '*) nil)
        ((> (%bound-value high-a) (%bound-value high-b)) nil)
        ((< (%bound-value high-a) (%bound-value high-b)) t)
        (t (or (consp high-a) (not (consp high-b))))))

(defun %range-empty-p (range)
  (destructuring-bind (kind low high) range
    (declare (ignore kind))
    (and (not (eq low '*)) (not (eq high '*))
         (or (> (%bound-value low) (%bound-value high))
             (and (= (%bound-value low) (%bound-value high)) (or (consp low) (consp high)))))))

(defun %range-subtypep (a b)
  (cond ((%range-empty-p a) (values t t))
        ((not (%kind-subtype-p (first a) (first b)))
         ;; A range of rationals or reals of more than one point holds
         ;; numbers that are not integers.
         (if (and (member (first a) '(rational real)) (eq (first b) 'integer)
                  (not (eq (second a) '*)) (not (consp (second a)))
                  (equal (second a) (third a)) (integerp (second a)))
             (values (and (%low-within-p (second a) (second b)) (%high-within-p (third a) (third b))) t)
             (values nil t)))
        (t (values (and (%low-within-p (second a) (second b)) (%high-within-p (third a) (third b))) t))))

;;; Arrays

(defun %array-subtypep (a b)
  (destructuring-bind (kind-a element-a dimensions-a) a
    (destructuring-bind (kind-b element-b dimensions-b) b
      (values (and (or (eq kind-b 'array) (eq kind-a 'simple-array))
                   (or (eq element-b '*) (equal element-a element-b))
                   (or (eq dimensions-b '*)
                       (and (listp dimensions-a) (= (length dimensions-a) (length dimensions-b))
                            (every (lambda (x y) (or (eq y '*) (eql x y))) dimensions-a dimensions-b))))
              t))))

(defun %normalized-array-type-p (type)
  (and (consp type) (member (car type) '(array simple-array)) (= (length type) 3)))

;;; Classes

(defun %class-name-p (type) (and (symbolp type) type (not (eq type t)) (find-class type nil) t))

(defun %as-class-type (type)
  "TYPE as the name of a class, when a range, array or cons type is of exactly
that class; otherwise TYPE."
  (cond ((and (%numeric-range type) (eq (second (%numeric-range type)) '*) (eq (third (%numeric-range type)) '*))
         (let ((kind (first (%numeric-range type)))) (if (eq kind 'double-float) 'double-float kind)))
        ((equal type '(array * *)) 'array)
        ((equal type '(array * (*))) 'vector)
        ((equal type '(array character (*))) 'string)
        ((equal type '(array bit (*))) 'bit-vector)
        ((equal type '(simple-array t (*))) 'simple-vector)
        (t type)))

;;; The relation

(defun %and-results (results)
  "T T when every result is T T; NIL T when one is NIL T; otherwise NIL NIL."
  (cond ((every (lambda (r) (and (first r) (second r))) results) (values t t))
        ((some (lambda (r) (and (not (first r)) (second r))) results) (values nil t))
        (t (values nil nil))))

(defun %type-equal (a b)
  "Whether the normalized types A and B are written alike, the objects of their
MEMBER types compared by EQL (CLHS 4.2.3)."
  (cond ((and (consp a) (eq (car a) 'member))
         (and (consp b) (eq (car b) 'member) (= (length a) (length b)) (every #'eql (cdr a) (cdr b))))
        ((and (consp a) (consp b)) (and (%type-equal (car a) (car b)) (%type-equal (cdr a) (cdr b))))
        (t (eql a b))))

(defun %complex-type-p (type) (or (eq type 'complex) (and (consp type) (eq (car type) 'complex))))
(defun %complex-part-type (type)
  "The upgraded part type of the normalized complex TYPE; REAL for COMPLEX."
  (if (consp type) (cadr type) 'real))

(defun %subtypep (a b)
  (cond ((or (eq b t) (null a) (%type-equal a b)) (values t t))
        ((and (consp a) (eq (car a) 'or))
         (%and-results (mapcar (lambda (x) (multiple-value-list (%subtypep x b))) (cdr a))))
        ((and (consp b) (eq (car b) 'and))
         (%and-results (mapcar (lambda (y) (multiple-value-list (%subtypep a y))) (cdr b))))
        ((and (consp a) (eq (car a) 'member))
         (values (every (lambda (x) (typep x b)) (cdr a)) t))
        ((and (consp b) (eq (car b) 'or) (every (lambda (y) (and (consp y) (eq (car y) 'not))) (cdr b))
              (%some-pair-disjoint-p (mapcar #'cadr (cdr b))))
         ;; A union of complements of disjoint types is T.
         (values t t))
        ((and (consp b) (eq (car b) 'or))
         (cond ((some (lambda (y) (%subtypep a y)) (cdr b)) (values t t))
               ;; A class disjoint from every type of the union is not within it.
               ((and (%class-name-p a) (every (lambda (y) (%disjoint-p a y)) (cdr b))) (values nil t))
               (t (values nil nil))))
        ((and (consp a) (eq (car a) 'and))
         (if (some (lambda (x) (%subtypep x b)) (cdr a)) (values t t) (values nil nil)))
        ((and (consp b) (eq (car b) 'not))
         (multiple-value-bind (included known) (%subtypep a (cadr b))
           (cond ((and included known) (values nil t))
                 ((%disjoint-p a (cadr b)) (values t t))
                 (t (values nil nil)))))
        ((and (consp a) (eq (car a) 'not))
         (values nil nil))
        ((and (eq a 'null) (consp b) (eq (car b) 'member)) (values (and (member nil (cdr b)) t) t))
        ((eq a t) (values nil (or (%class-name-p b) (and (consp b) (eq (car b) 'member)))))
        ((null b) (values nil (or (%class-name-p a) (%numeric-range a) (%normalized-array-type-p a))))
        ((and (%numeric-range a) (%numeric-range b)) (%range-subtypep (%numeric-range a) (%numeric-range b)))
        ((and (%normalized-array-type-p a) (%normalized-array-type-p b)) (%array-subtypep a b))
        ((and (%complex-type-p a) (%complex-type-p b))
         (%subtypep (%complex-part-type a) (%complex-part-type b)))
        ((and (consp a) (eq (car a) 'cons) (consp b) (eq (car b) 'cons))
         (%and-results (list (multiple-value-list (%subtypep (%normalize-type (if (cdr a) (cadr a) t))
                                                             (%normalize-type (if (cdr b) (cadr b) t))))
                             (multiple-value-list (%subtypep (%normalize-type (if (cddr a) (caddr a) t))
                                                             (%normalize-type (if (cddr b) (caddr b) t)))))))
        (t (let ((ca (%as-class-type (if (and (consp a) (member (car a) '(cons complex))) (car a) a)))
                 (cb (%as-class-type b)))
             (cond ((and (%class-name-p ca) (%class-name-p cb))
                    (values (and (member (find-class cb) (class-precedence-list (find-class ca))) t) t))
                   ((and (%class-name-p ca) (or (%numeric-range cb) (%normalized-array-type-p cb)))
                    ;; A class within a range or an array type: only the class
                    ;; of the range's kind or of the array type, which is not
                    ;; equal here, could be.
                    (values nil (not (eq ca 'standard-char))))
                   ((and (or (%numeric-range ca) (%normalized-array-type-p ca)) (%class-name-p cb))
                    (let ((kind (cond ((%numeric-range ca) (first (%numeric-range ca)))
                                      ((and (listp (third ca)) (= (length (third ca)) 1)) 'vector)
                                      (t 'array))))
                      (if (find-class kind nil)
                          (values (and (member (find-class cb) (class-precedence-list (find-class kind))) t) t)
                          (values nil nil))))
                   ((and (eq ca 'standard-char) (%class-name-p cb))
                    (values (and (member (find-class cb) (class-precedence-list (find-class 'character))) t) t))
                   (t (values nil nil)))))))

(defun %some-pair-disjoint-p (types)
  "Whether two of TYPES are known to be disjoint."
  (and types
       (or (some (lambda (other) (%disjoint-p (car types) other)) (cdr types))
           (%some-pair-disjoint-p (cdr types)))))

(defun %cons-type-p (type) (or (eq type 'cons) (and (consp type) (eq (car type) 'cons))))

(defun %disjoint-from-cons-p (type)
  "Whether the normalized TYPE has no cons: a numeric range, an array type, or a
class that is neither CONS nor a superclass of it: CONS is disjoint from
the other types of CLHS 4.2.2 and from classes defined by DEFCLASS, DEFSTRUCT
and DEFINE-CONDITION."
  (or (and (%numeric-range type) t)
      (%normalized-array-type-p type)
      (eq type 'standard-char)
      (and (consp type) (eq (car type) 'member) (notany #'consp (cdr type)))
      (and (%class-name-p type)
           (not (member (find-class type) (class-precedence-list (find-class 'cons)))))))

(defun %disjoint-p (a b)
  "Whether the types A and B, normalized, are known to have no common element."
  (let ((ra (%numeric-range a)) (rb (%numeric-range b)))
    (cond ((and ra rb)
           (or (and (member (first ra) '(integer rational ratio)) (eq (first rb) 'double-float))
               (and (eq (first ra) 'double-float) (member (first rb) '(integer rational ratio)))
               (and (not (eq (second ra) '*)) (not (eq (third rb) '*))
                    (> (%bound-value (second ra)) (%bound-value (third rb))))
               (and (not (eq (third ra) '*)) (not (eq (second rb) '*))
                    (< (%bound-value (third ra)) (%bound-value (second rb))))))
          ((and (consp a) (eq (car a) 'member)) (notany (lambda (x) (typep x b)) (cdr a)))
          ((or (%cons-type-p a) (%cons-type-p b)) (%disjoint-from-cons-p (if (%cons-type-p a) b a)))
          ;; A range is disjoint from what the class of its kind is.
          (ra (%disjoint-classes-p (first ra) (%as-class-type b)))
          (rb (%disjoint-classes-p (%as-class-type a) (first rb)))
          (t (%disjoint-classes-p (%as-class-type a) (%as-class-type b))))))

(defun %disjoint-classes-p (ca cb)
  "Whether CA and CB name built-in classes known to have no common element."
  (and (%class-name-p ca) (%class-name-p cb)
       (%built-in-class-p (find-class ca)) (%built-in-class-p (find-class cb))
       (not (member (find-class cb) (class-precedence-list (find-class ca))))
       (not (member (find-class ca) (class-precedence-list (find-class cb))))
       ;; Built-in classes without a common subclass among the
       ;; classes of Core are disjoint, except NULL, a subclass
       ;; of both SYMBOL and LIST.
       (not (and (member ca '(symbol list)) (member cb '(symbol list))))))

(defun %witness-against-p (a b)
  "Whether an object of a fixed sample, one of each kind, is of the normalized
type A and not of B, which shows that A is not a subtype of B. Types with
SATISFIES are not tested, since their predicates may have effects."
  (labels ((satisfies-p (type)
             (and (consp type) (or (eq (car type) 'satisfies) (some #'satisfies-p type)))))
    (and (not (satisfies-p a)) (not (satisfies-p b))
         (some (lambda (object)
                 (handler-case (and (typep object a) (not (typep object b)))
                   (error () nil)))
               (list 0 (expt 2 70) 1/2 1.5 #c(1 2) 'a nil (cons 1 2) "s" #\a #(1) #*1)))))

(defun subtypep (type-1 type-2 &optional environment)
  "Whether TYPE-1 is a subtype of TYPE-2, and whether that was determined. When
the rules leave it undetermined, an object of TYPE-1 that is not of TYPE-2
determines that it is not."
  (declare (ignore environment))
  (let ((a (%normalize-type type-1)) (b (%normalize-type type-2)))
    (multiple-value-bind (included known) (%subtypep a b)
      (cond (known (values included t))
            ((%witness-against-p a b) (values nil t))
            (t (values nil nil))))))
