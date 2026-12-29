;;;; 21-places.lisp
;;;; Setf expanders defined by programs, and the macros that modify several
;;;; places (CLHS 5.1.1, DEFSETF, DEFINE-SETF-EXPANDER, DEFINE-MODIFY-MACRO,
;;;; PSETF, SHIFTF, ROTATEF).
;;;;
;;;; Copyright (c) 2026 The EigenLisp Contributors. MIT License.
;;;;
;;;; 02-macros.lisp keeps the setf expanders of the standard places as
;;;; functions of the arguments of the place and the form of the new value
;;;; (%SET-SETF-EXPANDER). An expander defined by DEFINE-SETF-EXPANDER or by
;;;; the long form of DEFSETF is a function of the place and the environment
;;;; that returns the five values of a setf expansion; it is kept under the
;;;; property SETF-EXPANSION of its name, and this file redefines
;;;; GET-SETF-EXPANSION and %SETF-EXPANSION to use it first. It also redefines
;;;; SETF and the macros that modify one place, so that places are expanded
;;;; in their lexical environment: local macros and symbol macros are places,
;;;; and local functions shadow global setf expanders (CLHS 5.1.2). The setf
;;;; expanders of VALUES and GETF are defined at its end.

(defun %setf-expansion-function (name)
  "The setf expansion function of NAME defined by a program, or NIL."
  (and (symbolp name) (get name 'setf-expansion)))

(defun get-setf-expansion (place &optional environment)
  "Returns, as five values, the temporary variables of PLACE, their value forms,
the variables of the new values, the form that stores them and the form that
reads the place."
  (cond ((symbolp place)
         (let ((store (gensym "NEW")))
           (values nil nil (list store) (list 'setq place store) place)))
        ((%setf-expansion-function (car place))
         (funcall (%setf-expansion-function (car place)) place environment))
        ((and (get (car place) '%macro-function) (not (get (car place) 'setf-expander)))
         (get-setf-expansion (macroexpand-1 place environment) environment))
        (t
         (let ((temporaries (mapcar (lambda (argument) (gensym "ARGUMENT")) (cdr place)))
               (store (gensym "NEW")))
           (values temporaries (cdr place) (list store)
                   (%setf-expansion (cons (car place) temporaries) store)
                   (cons (car place) temporaries))))))

(defun %expansion-form (place value)
  "The form that stores the values of VALUE in PLACE, through its setf
expansion, and returns them."
  (multiple-value-bind (temporaries values stores setter) (get-setf-expansion place)
    (list 'let* (%binding-pairs temporaries values)
          (list 'multiple-value-bind stores value setter))))

(defun %setf-expansion (place value)
  "The form that stores the value of VALUE in PLACE and returns it."
  (cond ((symbolp place) (list 'setq place value))
        ((%setf-expansion-function (car place)) (%expansion-form place value))
        ((get (car place) 'setf-expander)
         (funcall (get (car place) 'setf-expander) (cdr place) value))
        ((get (car place) '%macro-function)
         (%setf-expansion (macroexpand-1 place) value))
        (t (list* 'funcall (list 'function (list 'setf (car place))) value (cdr place)))))

(defmacro define-setf-expander (access-fn lambda-list &body body)
  "Defines how SETF stores into a place whose operator is ACCESS-FN: BODY,
with LAMBDA-LIST bound to the arguments of the place, returns the five values
of its setf expansion."
  `(eval-when (:compile-toplevel :load-toplevel :execute)
     (%put ',access-fn 'setf-expansion ,(%macro-expander access-fn lambda-list body))
     ',access-fn))
(%wrap-definer 'define-setf-expander (lambda (form) (%record-form (second form) 'setf (%body-documentation (cdddr form)))))

(defun %defsetf-expansion (place environment store-count function)
  "The setf expansion of PLACE for the long form of DEFSETF: FUNCTION, of the
temporaries of the arguments and STORE-COUNT store variables, returns the
store form."
  (let ((temporaries nil) (values nil) (arguments nil) (stores nil))
    (dolist (argument (cdr place))
      (if (constantp argument environment)
          (push argument arguments)
          (let ((temporary (gensym "ARGUMENT")))
            (push temporary temporaries)
            (push argument values)
            (push temporary arguments))))
    (dotimes (i store-count) (push (gensym "NEW") stores))
    (setq arguments (nreverse arguments))
    (values (nreverse temporaries) (nreverse values) stores
            (apply function (append stores arguments))
            (cons (car place) arguments))))

(defmacro defsetf (access-fn &rest arguments)
  "Defines how SETF stores into a place whose operator is ACCESS-FN. In the
short form, (DEFSETF ACCESS-FN UPDATE-FN), the update function receives the
arguments of the place and then the new value. In the long form, (DEFSETF
ACCESS-FN LAMBDA-LIST (STORE-VARIABLE*) BODY), BODY returns the store form."
  (if (and arguments (listp (car arguments)))
      (let ((lambda-list (first arguments))
            (store-variables (second arguments))
            (parsed (%parse-body (cddr arguments) t))
            (environment (gensym "ENVIRONMENT")))
        `(eval-when (:compile-toplevel :load-toplevel :execute)
           (%put ',access-fn 'setf-expansion
                 (lambda (place ,environment)
                   (%defsetf-expansion place ,environment ,(length store-variables)
                                       (lambda (,@store-variables ,@lambda-list)
                                         ,@(first parsed)
                                         (block ,access-fn ,@(third parsed))))))
           ',access-fn))
      (let ((update-fn (first arguments)))
        `(eval-when (:compile-toplevel :load-toplevel :execute)
           (%put ',access-fn 'setf-expansion
                 (lambda (place environment)
                   (%defsetf-expansion place environment 1
                                       (lambda (store &rest arguments)
                                         (append (list ',update-fn) arguments (list store))))))
           ',access-fn))))
(%wrap-definer 'defsetf
               (lambda (form)
                 (%record-form (second form) 'setf
                               (if (listp (third form)) (%body-documentation (cdr (cdddr form))) (fourth form)))))

(defun %lambda-list-call-arguments (lambda-list)
  "The forms that pass the parameters of the ordinary LAMBDA-LIST, required and
optional, then the rest list, as a list of forms for LIST*."
  (let ((forms nil) (rest nil) (state :required))
    (dolist (item lambda-list)
      (cond ((eq item '&optional) (setq state :optional))
            ((eq item '&rest) (setq state :rest))
            ((eq state :rest) (setq rest item))
            (t (push (if (consp item) (car item) item) forms))))
    (nreverse (cons rest forms))))

(defmacro define-modify-macro (name lambda-list function &optional documentation)
  "Defines NAME, a macro of a place and LAMBDA-LIST, which stores in the place
the value of FUNCTION applied to the old value and the arguments."
  (let ((place (gensym "PLACE")) (environment (gensym "ENVIRONMENT")))
    `(defmacro ,name (,place ,@lambda-list &environment ,environment)
       ,@(if documentation (list documentation) nil)
       (%modify-call ,place ',function (list* ,@(%lambda-list-call-arguments lambda-list))
                     ,environment))))
(%wrap-definer 'define-modify-macro (lambda (form) (%record-form (second form) 'function (fifth form))))

(defun %modify-call (place function arguments environment)
  "The form that stores in PLACE the value of FUNCTION of its old value and the
forms ARGUMENTS."
  (multiple-value-bind (temporaries values stores setter getter) (get-setf-expansion place environment)
    (list 'let* (append (%binding-pairs temporaries values)
                        (list (list (car stores) (list* function getter arguments))))
          setter)))

(defmacro pushnew (item place &rest keys &key key test test-not &environment environment)
  "Stores in PLACE its list with ITEM added unless an element of it is the
same, as ADJOIN of KEYS tests; returns the new list."
  (declare (ignore key test test-not))
  (let ((value (gensym "ITEM")))
    (multiple-value-bind (temporaries values stores setter getter) (get-setf-expansion place environment)
      ;; ITEM is evaluated before the subforms of PLACE (CLHS 5.1.1.1).
      `(let* ((,value ,item)
              ,@(%binding-pairs temporaries values)
              (,(car stores) (adjoin ,value ,getter ,@keys)))
         ,setter))))

(defun %expansions (places &optional environment)
  "The setf expansions of PLACES in ENVIRONMENT, each a list of its five values."
  (mapcar (lambda (place) (multiple-value-list (get-setf-expansion place environment))) places))

(defun %expansion-bindings (expansions)
  (if (null expansions)
      nil
      (append (%binding-pairs (first (car expansions)) (second (car expansions)))
              (%expansion-bindings (cdr expansions)))))

(defun %store-all (expansions value-forms body)
  "BODY within the bindings of the store variables of each of EXPANSIONS to the
values of the corresponding form of VALUE-FORMS, all evaluated first."
  (if (null expansions)
      body
      (list 'multiple-value-bind (third (car expansions)) (car value-forms)
            (%store-all (cdr expansions) (cdr value-forms) body))))

(defmacro psetf (&rest pairs &environment environment)
  "Stores the values of PAIRS in their places in parallel; returns NIL."
  (let ((places nil) (forms nil))
    (loop (when (null pairs) (return))
          (push (car pairs) places)
          (push (cadr pairs) forms)
          (setq pairs (cddr pairs)))
    (let ((expansions (%expansions (nreverse places) environment)))
      ;; The subforms of each place, then its value form, from left to right
      ;; (CLHS 5.1.1.1); then every store.
      (%psetf-nest expansions (nreverse forms)
                   (append (list 'progn) (mapcar #'fourth expansions) (list nil))))))

(defun %psetf-nest (expansions value-forms body)
  "BODY within, for each of EXPANSIONS in turn, the bindings of its temporaries
and of its store variables to the values of its form of VALUE-FORMS."
  (if (null expansions)
      body
      (list 'let* (%binding-pairs (first (car expansions)) (second (car expansions)))
            (list 'multiple-value-bind (third (car expansions)) (car value-forms)
                  (%psetf-nest (cdr expansions) (cdr value-forms) body)))))

(defmacro shiftf (&rest places-and-value &environment environment)
  "Stores in each place the value of the next, and in the last place the value
of the last form; returns the old values of the first place."
  (let* ((places (butlast places-and-value))
         (expansions (%expansions places environment))
         (old (gensym "OLD")))
    (list 'let* (append (%expansion-bindings expansions)
                        (list (list old (list 'multiple-value-list (fifth (car expansions))))))
          (%store-all expansions
                      (append (mapcar #'fifth (cdr expansions)) (last places-and-value))
                      (append (list 'progn) (mapcar #'fourth expansions)
                              (list (list 'values-list old)))))))

(defmacro rotatef (&rest places &environment environment)
  "Stores in each place the value of the next, and in the last place the old
value of the first; returns NIL."
  (if (null places)
      nil
      (let ((expansions (%expansions places environment)))
        (list 'let* (%expansion-bindings expansions)
              (%store-all expansions
                          (append (mapcar #'fifth (cdr expansions)) (list (fifth (car expansions))))
                          (append (list 'progn) (mapcar #'fourth expansions) (list nil)))))))

;;; Places in the lexical environment (CLHS 5.1.2). A symbol macro, global or
;;; local, is a place that stands for its expansion. An operator defined
;;; locally by FLET or LABELS is a function, whatever setf expander its name has
;;; globally (CLHS 5.1.2.9); one defined locally by MACROLET is a macro.

(defun %local-operator (name environment)
  "How NAME is defined locally in ENVIRONMENT: :FUNCTION, :MACRO, or NIL."
  (cond ((null environment) nil)
        ((local-function-p name environment) :function)
        ((local-macro name environment) :macro)
        (t nil)))

(defun %generic-expansion (place environment)
  "The setf expansion of the function form PLACE: its arguments in
temporaries, stored by %SETF-EXPANSION."
  (let ((temporaries (mapcar (lambda (argument) (declare (ignore argument)) (gensym "ARGUMENT"))
                             (cdr place)))
        (store (gensym "NEW")))
    (values temporaries (cdr place) (list store)
            (%setf-expansion (cons (car place) temporaries) store environment)
            (cons (car place) temporaries))))

(defun get-setf-expansion (place &optional environment)
  "Returns, as five values, the temporary variables of PLACE, their value forms,
the variables of the new values, the form that stores them and the form that
reads the place, in ENVIRONMENT."
  (if (symbolp place)
      (multiple-value-bind (expansion expanded) (macroexpand-1 place environment)
        (if expanded
            (get-setf-expansion expansion environment)
            (let ((store (gensym "NEW")))
              (values nil nil (list store) (list 'setq place store) place))))
      (let ((local (%local-operator (car place) environment)))
        (cond ((eq local :function) (%generic-expansion place environment))
              ((eq local :macro)
               (get-setf-expansion (macroexpand-1 place environment) environment))
              ((%setf-expansion-function (car place))
               (funcall (%setf-expansion-function (car place)) place environment))
              ((and (get (car place) '%macro-function) (not (get (car place) 'setf-expander)))
               (get-setf-expansion (macroexpand-1 place environment) environment))
              (t (%generic-expansion place environment))))))

(defun %expansion-form (place value &optional environment)
  "The form that stores the values of VALUE in PLACE, through its setf
expansion, and returns them."
  (multiple-value-bind (temporaries forms stores setter) (get-setf-expansion place environment)
    (list 'let* (%binding-pairs temporaries forms)
          (list 'multiple-value-bind stores value setter))))

(defun %setf-expansion (place value &optional environment)
  "The form that stores the value of VALUE in PLACE, in ENVIRONMENT, and
returns it."
  (if (symbolp place)
      (multiple-value-bind (expansion expanded) (macroexpand-1 place environment)
        (if expanded
            (%setf-expansion expansion value environment)
            (list 'setq place value)))
      (let ((local (%local-operator (car place) environment)))
        (cond ((eq local :function)
               (list* 'funcall (list 'function (list 'setf (car place))) value (cdr place)))
              ((eq local :macro)
               (%setf-expansion (macroexpand-1 place environment) value environment))
              ((%setf-expansion-function (car place)) (%expansion-form place value environment))
              ((get (car place) 'setf-expander)
               (funcall (get (car place) 'setf-expander) (cdr place) value))
              ((get (car place) '%macro-function)
               (%setf-expansion (macroexpand-1 place environment) value environment))
              (t (list* 'funcall (list 'function (list 'setf (car place))) value (cdr place)))))))

(defmacro setf (&rest pairs &environment environment)
  "Stores each value of PAIRS in its place, in order, and returns the last."
  (when (oddp (length pairs))
    (%program-error "SETF of an odd number of arguments:" pairs))
  (let ((forms nil))
    (loop (when (null pairs) (return))
          (push (%setf-expansion (car pairs) (cadr pairs) environment) forms)
          (setq pairs (cddr pairs)))
    (cond ((null forms) nil)
          ((null (cdr forms)) (car forms))
          (t (cons 'progn (nreverse forms))))))

(defun %modify-place (place update &optional environment bindings)
  "The form that binds the temporaries of PLACE, then BINDINGS, and stores the
value of the form that UPDATE returns from the form reading the place. The
place is read after BINDINGS are evaluated (CLHS 5.1.3)."
  (multiple-value-bind (temporaries forms stores setter getter) (get-setf-expansion place environment)
    (list 'let* (append (%binding-pairs temporaries forms)
                        bindings
                        (list (list (car stores) (funcall update getter))))
          setter)))

(defmacro incf (place &optional (delta 1) &environment environment)
  "Adds DELTA to the number in PLACE; returns the new number."
  (let ((value (gensym "DELTA")))
    (%modify-place place (lambda (getter) (list '+ getter value)) environment (list (list value delta)))))
(defmacro decf (place &optional (delta 1) &environment environment)
  "Subtracts DELTA from the number in PLACE; returns the new number."
  (let ((value (gensym "DELTA")))
    (%modify-place place (lambda (getter) (list '- getter value)) environment (list (list value delta)))))
(defmacro push (object place &environment environment)
  "Stores in PLACE its list with OBJECT consed onto it; returns the new list."
  (let ((value (gensym "OBJECT")))
    (list 'let (list (list value object))
          (%modify-place place (lambda (getter) (list 'cons value getter)) environment))))
(defmacro pop (place &environment environment)
  "Stores in PLACE the rest of its list; returns the first element."
  (multiple-value-bind (temporaries forms stores setter getter) (get-setf-expansion place environment)
    (let ((list (gensym "LIST")))
      (list 'let* (append (%binding-pairs temporaries forms)
                          (list (list list getter) (list (car stores) (list 'cdr list))))
            setter
            (list 'car list)))))

(defmacro multiple-value-setq (variables form)
  "Assigns the values of FORM to VARIABLES, as SETF of VALUES does, so that a
symbol macro among them is a place; returns the first value of FORM."
  (if (null variables)
      (list 'values form)
      (list 'values (list* 'setf (list* 'values variables) (list form)))))

;;; SETF of VALUES (CLHS 5.1.2.3): the first store variable of each place
;;; receives a value; any others of that place are NIL.

(define-setf-expander values (&rest places &environment environment)
  (let ((temporaries nil) (forms nil) (stores nil) (setters nil) (getters nil))
    (dolist (place places)
      (multiple-value-bind (place-temporaries place-values place-stores setter getter)
          (get-setf-expansion place environment)
        (setq temporaries (append temporaries place-temporaries)
              forms (append forms place-values)
              stores (append stores (list (car place-stores)))
              setters (append setters
                              (list (if (cdr place-stores)
                                        (list 'let (mapcar (lambda (store) (list store nil))
                                                           (cdr place-stores))
                                              setter)
                                        setter)))
              getters (append getters (list getter)))))
    (values temporaries forms stores
            (list 'values-list (list* 'list setters))
            (list* 'values getters))))

;;; SETF of LDB and of MASK-FIELD store into their place through its own
;;; setf expansion (CLHS, LDB; CLHS, MASK-FIELD).

(define-setf-expander ldb (bytespec place &environment environment)
  (multiple-value-bind (temporaries values stores setter getter) (get-setf-expansion place environment)
    (let ((byte (gensym "BYTE")) (store (gensym "NEW")))
      (values (cons byte temporaries) (cons bytespec values) (list store)
              `(let ((,(car stores) (dpb ,store ,byte ,getter))) ,setter ,store)
              `(ldb ,byte ,getter)))))

(define-setf-expander mask-field (bytespec place &environment environment)
  (multiple-value-bind (temporaries values stores setter getter) (get-setf-expansion place environment)
    (let ((byte (gensym "BYTE")) (store (gensym "NEW")))
      (values (cons byte temporaries) (cons bytespec values) (list store)
              `(let ((,(car stores) (deposit-field ,store ,byte ,getter))) ,setter ,store)
              `(mask-field ,byte ,getter)))))

;;; SETF of THE and of APPLY (CLHS 5.1.2.6, 5.1.2.5).

(define-setf-expander the (type place &environment environment)
  (multiple-value-bind (temporaries values stores setter getter) (get-setf-expansion place environment)
    (values temporaries values stores
            `(let ,(mapcar (lambda (store) `(,store (the ,type ,store))) (list (car stores))) ,setter)
            `(the ,type ,getter))))

(defun %apply-setf (name value &rest arguments)
  "Stores VALUE in the place (APPLY #'NAME ARGUMENTS...), whose last argument
is a list of further arguments: for AREF, BIT and SBIT, and for a function
with a setf function."
  (let ((arguments (apply #'list* arguments)))
    (case name
      ((aref) (apply #'%set-aref (append arguments (list value))))
      ((bit sbit) (apply #'%set-bit (append arguments (list value))))
      (t (apply (fdefinition (list 'setf name)) value arguments)))
    value))

(define-setf-expander apply (function &rest arguments)
  (unless (and (consp function) (eq (car function) 'function) (symbolp (cadr function)))
    (error "SETF of APPLY requires a function named by (FUNCTION NAME): ~S" function))
  (let ((temporaries (mapcar (lambda (argument) (declare (ignore argument)) (gensym "ARGUMENT")) arguments))
        (store (gensym "NEW")))
    (values temporaries arguments (list store)
            `(%apply-setf ',(cadr function) ,store ,@temporaries)
            `(apply ,function ,@temporaries))))

;;; SETF of GETF (CLHS GETF).

(defun %putf (plist indicator value)
  "PLIST with the property INDICATOR set to VALUE: changed in place when it
has the property, and otherwise with the property consed onto its front."
  (do ((tail plist (cddr tail)))
      ((null tail) (list* indicator value plist))
    (when (eq (car tail) indicator)
      (setf (cadr tail) value)
      (return plist))))

(define-setf-expander getf (place indicator &optional (default nil default-p) &environment environment)
  (multiple-value-bind (temporaries forms stores setter getter) (get-setf-expansion place environment)
    (let ((key (gensym "INDICATOR")) (fallback (gensym "DEFAULT")) (store (gensym "NEW")))
      (values (append temporaries (list key) (if default-p (list fallback) nil))
              (append forms (list indicator) (if default-p (list default) nil))
              (list store)
              (list 'let (list (list (car stores) (list '%putf getter key store)))
                    setter
                    store)
              (list* 'getf getter key (if default-p (list fallback) nil))))))
