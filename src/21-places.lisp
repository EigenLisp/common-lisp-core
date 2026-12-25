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
;;;; GET-SETF-EXPANSION and %SETF-EXPANSION to use it first.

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
        (t (list* 'funcall (list '%setf-function (list 'quote (car place))) value (cdr place)))))

(defmacro define-setf-expander (access-fn lambda-list &body body)
  "Defines how SETF stores into a place whose operator is ACCESS-FN: BODY,
with LAMBDA-LIST bound to the arguments of the place, returns the five values
of its setf expansion."
  `(eval-when (:compile-toplevel :load-toplevel :execute)
     (%put ',access-fn 'setf-expansion ,(%macro-expander access-fn lambda-list body))
     ',access-fn))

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

(defun %expansions (places)
  "The setf expansions of PLACES, each a list of its five values."
  (mapcar (lambda (place) (multiple-value-list (get-setf-expansion place))) places))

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

(defmacro psetf (&rest pairs)
  "Stores the values of PAIRS in their places in parallel; returns NIL."
  (let ((places nil) (forms nil))
    (loop (when (null pairs) (return))
          (push (car pairs) places)
          (push (cadr pairs) forms)
          (setq pairs (cddr pairs)))
    (let ((expansions (%expansions (nreverse places))))
      (list 'let* (%expansion-bindings expansions)
            (%store-all expansions (nreverse forms)
                        (append (list 'progn) (mapcar #'fourth expansions) (list nil)))))))

(defmacro shiftf (&rest places-and-value)
  "Stores in each place the value of the next, and in the last place the value
of the last form; returns the old values of the first place."
  (let* ((places (butlast places-and-value))
         (expansions (%expansions places))
         (old (gensym "OLD")))
    (list 'let* (append (%expansion-bindings expansions)
                        (list (list old (list 'multiple-value-list (fifth (car expansions))))))
          (%store-all expansions
                      (append (mapcar #'fifth (cdr expansions)) (last places-and-value))
                      (append (list 'progn) (mapcar #'fourth expansions)
                              (list (list 'values-list old)))))))

(defmacro rotatef (&rest places)
  "Stores in each place the value of the next, and in the last place the old
value of the first; returns NIL."
  (if (null places)
      nil
      (let ((expansions (%expansions places)))
        (list 'let* (%expansion-bindings expansions)
              (%store-all expansions
                          (append (mapcar #'fifth (cdr expansions)) (list (fifth (car expansions))))
                          (append (list 'progn) (mapcar #'fourth expansions) (list nil)))))))
