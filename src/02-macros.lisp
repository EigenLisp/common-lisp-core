;;;; 02-macros.lisp
;;;; DEFMACRO with destructuring lambda lists, DEFUN, global variables, the
;;;; standard control macros, and SETF and its places.
;;;;
;;;; Copyright (c) 2026 The EigenLisp Contributors. MIT License.
;;;;
;;;; From this file on, Core is compiled form by form as it is read. A macro is
;;;; in effect from the form after its definition. Until this file redefines
;;;; them, DEFMACRO and DEFUN are those of the bootstrap layer: their lambda
;;;; lists are ordinary, and DEFUN makes no block.

;;; Documentation strings. From here on, each defining macro records the
;;; documentation strings of its definitions, so that every documented
;;; definition of Core keeps its documentation (CLHS, DOCUMENTATION). Until
;;; 24-documentation.lisp makes the table of documentation, the strings are
;;; kept in a list, most recent first; that file moves them into the table.
(%put '*%pending-documentation* '%special t)
(setq *%pending-documentation* nil)
(defun %record-documentation (object doc-type string)
  (if (stringp string)
      (setq *%pending-documentation* (cons (list object doc-type string) *%pending-documentation*)))
  string)
;; The DEFUN of the bootstrap layer, recording the documentation string of a
;; body that begins with one.
(defmacro defun (name parameters &body body)
  `(progn (fset ',name (lambda ,parameters ,@body))
          ,@(if (if (stringp (car body)) (cdr body) nil)
                (list (list '%record-documentation (list 'quote name) ''function (car body)))
                nil)
          ',name))

;;; Calls

;;; The arguments of APPLY as one list: the last argument is a list of
;;; arguments.
(defun %spread (arguments)
  (if (null (cdr arguments)) (car arguments) (cons (car arguments) (%spread (cdr arguments)))))
(defun %function (designator)
  "The function that DESIGNATOR, a function or a symbol, designates: an
UNDEFINED-FUNCTION error for a symbol without a global function, a TYPE-ERROR
for any other object."
  (cond ((functionp designator) designator)
        ((symbolp designator)
         (let ((function (%object-ref designator 2)))
           (if (functionp function) function (error 'undefined-function :name designator))))
        (t (error 'type-error :datum designator :expected-type '(or function symbol)))))
(defun apply (function argument &rest arguments)
  (%apply-list (%function function) (%spread (cons argument arguments))))
(defun funcall (function &rest arguments)
  (%apply-list (%function function) arguments))

;;; Symbols

;;; The functions below read and write the slots of symbols through unchecked
;;; primitives, so they check their arguments first: a TYPE-ERROR, as the
;;; standard requires, in place of a fault of the kernel.
(defun %check-symbol (object)
  (if (symbolp object) object (error 'type-error :datum object :expected-type 'symbol)))
(defun %function-name-p (object)
  "True when OBJECT is a function name: a symbol or a list (SETF symbol)."
  (or (symbolp object)
      (and (consp object) (eq (car object) 'setf) (consp (cdr object)) (symbolp (cadr object))
           (null (cddr object)))))
(defun %check-function-name (object)
  (if (%function-name-p object)
      object
      (error 'type-error :datum object :expected-type '(or symbol (cons (eql setf) (cons symbol null))))))

(defun boundp (symbol) (not (eq (%object-ref (%check-symbol symbol) 1) (%unbound))))
(defun symbol-value (symbol) (%symbol-value (%check-symbol symbol)))
(defun set (symbol value) (%set-symbol-value (%check-symbol symbol) value))
(defun symbol-function (symbol)
  "The global function of SYMBOL; for a macro, its macro function, and for a
special operator, NIL. A symbol that names neither signals an
UNDEFINED-FUNCTION error (CLHS, SYMBOL-FUNCTION)."
  (let ((function (%object-ref (%check-symbol symbol) 2)))
    (cond ((functionp function) function)
          ((get symbol '%macro-function))
          ((%special-form-p symbol) nil)
          (t (error 'undefined-function :name symbol)))))
(defun %plist-cell (plist indicator)
  "The tail of PLIST whose car is the value of INDICATOR, or NIL."
  (cond ((null plist) nil)
        ((eq (car plist) indicator) (cdr plist))
        (t (%plist-cell (cddr plist) indicator))))
(defun symbol-plist (symbol) (%object-ref (%check-symbol symbol) 3))
(defun get (symbol indicator &optional default)
  "The value of the property INDICATOR of SYMBOL, or DEFAULT."
  (let ((cell (%plist-cell (%object-ref (%check-symbol symbol) 3) indicator)))
    (if cell (car cell) default)))
(defun fboundp (name)
  "Whether NAME names a function, a macro or a special operator."
  (%check-function-name name)
  (if (symbolp name)
      (or (functionp (%object-ref name 2)) (and (get name (quote %macro-function)) t) (and (%special-form-p name) t))
      (functionp (get (cadr name) 'setf-function))))
(defun symbol-name (symbol) (%object-ref (%check-symbol symbol) 0))
(defun %set-setf-function (name function) (%put name 'setf-function function) function)
(defun %setf-function (name)
  (let ((function (get name 'setf-function)))
    (if (functionp function) function (error "Undefined function:" (list 'setf name)))))
(defun identity (object) object)
(defun %check-proper-list (list tail)
  "LIST, whose tail TAIL is walked to its end; a TYPE-ERROR when that end is
not NIL."
  (cond ((null tail) list)
        ((consp tail) (%check-proper-list list (cdr tail)))
        (t (error 'type-error :datum list :expected-type '(and list (satisfies %proper-list-p))))))
(defun values-list (list)
  "The elements of the proper list LIST as multiple values."
  (%values-list (%check-proper-list list list)))
(defun values (&rest objects) (%values-list objects))

;;; A new uninterned symbol, named PREFIX.
(defun gensym (&optional (prefix "G"))
  (let ((symbol (%allocate-object 15 5 5)))
    (%object-set symbol 0 prefix)
    (%object-set symbol 1 (%unbound))
    (%gensym-counter-next)
    symbol))

;;; Bodies: the declarations and documentation at the head of a body.

;;; Returns, as a list (DECLARATIONS DOCUMENTATION FORMS), the parts of BODY;
;;; a documentation string is recognized when ALLOW-DOCUMENTATION is true and
;;; forms follow it.
(defun %parse-body (body allow-documentation)
  (%parse-body-1 body allow-documentation nil nil))
(defun %parse-body-1 (body allow-documentation declarations documentation)
  (cond ((and (consp (car body)) (eq (car (car body)) 'declare))
         (%parse-body-1 (cdr body) allow-documentation
                        (append declarations (list (car body))) documentation))
        ((and allow-documentation (null documentation) (stringp (car body)) (cdr body))
         (%parse-body-1 (cdr body) allow-documentation declarations (car body)))
        (t (list declarations documentation body))))

;;; Destructuring lambda lists

(setq *lambda-list-keywords*
      '(&optional &rest &body &key &allow-other-keys &aux &whole &environment))

(defun %destructuring-error (whole lambda-list)
  (%program-error "The list does not match the lambda list:" (list whole lambda-list)))

;;; Returns the bindings, for LET*, that destructure the value of the variable
;;; WHOLE by LAMBDA-LIST, a destructuring lambda list without &ENVIRONMENT.
(defun %destructuring-bindings (lambda-list whole)
  ;; &WHOLE, first in a destructuring lambda list, at any level, binds its
  ;; pattern to the whole list (CLHS 3.4.5).
  (if (and (consp lambda-list) (eq (car lambda-list) '&whole))
      (append (%destructure-pattern (cadr lambda-list) whole)
              (%destructuring-bindings (cddr lambda-list) whole))
      (let ((rest (gensym "REST")))
        (cons (list rest whole)
              (%destructure-items lambda-list rest whole lambda-list :required)))))

;;; Binds PATTERN, a variable or a nested lambda list, to the value of FORM.
;;; NIL is the empty lambda list, which matches only NIL (CLHS 3.4.4).
(defun %destructure-pattern (pattern form)
  (cond ((null pattern)
         (list (list (gensym "CHECK")
                     `(if ,form (%destructuring-error ,form nil) nil))))
        ((symbolp pattern)
         (list (list pattern form)))
        (t
         (let ((whole (gensym "WHOLE")))
           (cons (list whole form) (%destructuring-bindings pattern whole))))))

(defun %destructure-items (items rest whole lambda-list state)
  (cond ((null items)
         (if (memq state '(:required :optional))
             (list (list (gensym "CHECK")
                         `(if ,rest (%destructuring-error ,whole ',lambda-list) nil)))
             nil))
        ((atom items) (list (list items rest)))
        ((memq (car items) *lambda-list-keywords*)
         (case (car items)
           ((&optional) (%destructure-items (cdr items) rest whole lambda-list :optional))
           ((&rest &body)
            ;; The parameter may be a pattern itself (CLHS 3.4.4).
            (append (%destructure-pattern (cadr items) rest)
                    (%destructure-items (cddr items) rest whole lambda-list :rest)))
           ((&key)
            (append (if (memq '&allow-other-keys items)
                        nil
                        (list (list (gensym "CHECK")
                                    `(%check-keys ,rest ',(%key-names (cdr items))))))
                    (%destructure-items (cdr items) rest whole lambda-list :key)))
           ((&allow-other-keys) (%destructure-items (cdr items) rest whole lambda-list state))
           ((&aux) (%destructure-items (cdr items) rest whole lambda-list :aux))
           (t (error "Misplaced lambda list keyword:" (car items)))))
        (t
         (let ((item (car items)))
           (case state
             ((:required)
              (append (%destructure-pattern
                       item `(if ,rest (car ,rest) (%destructuring-error ,whole ',lambda-list)))
                      (list (list rest `(cdr ,rest)))
                      (%destructure-items (cdr items) rest whole lambda-list state)))
             ((:optional)
              (let ((pattern (if (consp item) (car item) item))
                    (default (if (consp item) (cadr item) nil))
                    (supplied (if (consp item) (caddr item) nil)))
                (append (if supplied (list (list supplied `(not (null ,rest)))) nil)
                        (%destructure-pattern pattern `(if ,rest (car ,rest) ,default))
                        (list (list rest `(cdr ,rest)))
                        (%destructure-items (cdr items) rest whole lambda-list state))))
             ((:key)
              (let* ((parsed (%parse-key item))
                     (value (gensym "VALUE")))
                (append (list (list value `(%key-value ,rest ',(first parsed))))
                        (if (fourth parsed)
                            (list (list (fourth parsed) `(not (eq ,value '%no-key))))
                            nil)
                        (%destructure-pattern (second parsed)
                                              `(if (eq ,value '%no-key) ,(third parsed) ,value))
                        (%destructure-items (cdr items) rest whole lambda-list state))))
             ((:aux)
              (append (if (consp item)
                          (list (list (car item) (cadr item)))
                          (list (list item nil)))
                      (%destructure-items (cdr items) rest whole lambda-list state)))
             (t (error "Parameters after &REST:" items)))))))

;;; The keywords of the &KEY parameters ITEMS, up to the next lambda list
;;; keyword.
(defun %key-names (items)
  (if (or (null items) (memq (car items) *lambda-list-keywords*))
      nil
      (cons (first (%parse-key (car items))) (%key-names (cdr items)))))

;;; Returns, as a list (WHOLE ENVIRONMENT REST), the &WHOLE and &ENVIRONMENT
;;; variables of the macro lambda list LAMBDA-LIST, and the lambda list
;;; without them.
(defun %macro-lambda-list-parts (lambda-list)
  (let ((whole nil) (environment nil) (rest lambda-list))
    (when (and (consp rest) (eq (car rest) '&whole))
      (setq whole (cadr rest))
      (setq rest (cddr rest)))
    (let ((position (%environment-position rest 0)))
      (when position
        (setq environment (nth (+ position 1) rest))
        (setq rest (append (%list-prefix rest position) (nthcdr (+ position 2) rest)))))
    (list whole environment rest)))
(defun %environment-position (list index)
  (cond ((atom list) nil)
        ((eq (car list) '&environment) index)
        (t (%environment-position (cdr list) (+ index 1)))))
(defun %list-prefix (list count)
  (if (= count 0) nil (cons (car list) (%list-prefix (cdr list) (- count 1)))))

;;; The expander of a macro: a function of the form and the environment.
;;; The defining macros record their documentation strings: each is wrapped
;;; by %WRAP-DEFINER where it is defined.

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
  (cond ((null options) nil)
        ((if (consp (car options)) (eq (car (car options)) :documentation) nil)
         (second (car options)))
        (t (%option-documentation (cdr options)))))

(defun %skip-options (items keys)
  "ITEMS without the conses at its head whose cars are among KEYS."
  (if (if (consp (car items)) (member (car (car items)) keys) nil)
      (%skip-options (cdr items) keys)
      items))

(defun %wrap-definer (name recorder)
  "Redefines the macro NAME so that its expansion first evaluates the forms
that RECORDER, a function of the macro form, returns."
  (let ((expander (get name '%macro-function)))
    (%define-macro name
                   (lambda (form environment)
                     (let ((records (funcall recorder form))
                           (expansion (funcall expander form environment)))
                       (if records (append (list 'progn) records (list expansion)) expansion))))))

(defun %macro-expander (name lambda-list body)
  (let* ((parts (%macro-lambda-list-parts lambda-list))
         (parsed (%parse-body body t))
         (form (gensym "FORM"))
         (environment (gensym "ENVIRONMENT"))
         (arguments (gensym "ARGUMENTS")))
    `(lambda (,form ,environment)
       (let* (,@(if (first parts) (%destructure-pattern (first parts) form) nil)
              ,@(if (second parts) (list (list (second parts) environment)) nil)
              (,arguments (cdr ,form))
              ,@(%destructuring-bindings (third parts) arguments))
         ,@(first parsed)
         (block ,name ,@(third parsed))))))

(%define-macro 'defmacro
               (lambda (form environment)
                 ;; The macro is defined at compile time too (CLHS, DEFMACRO).
                 `(eval-when (:compile-toplevel :load-toplevel :execute)
                    (%define-macro ',(cadr form)
                                   ,(%macro-expander (cadr form) (caddr form) (cdddr form)))
                    ',(cadr form))))
(%wrap-definer 'defmacro (lambda (form) (%record-form (second form) 'function (%body-documentation (cdddr form)))))

;;; Backquote with nesting (CLHS 2.4.6): an inner backquote raises the level,
;;; and a comma is evaluated only at the level of the outermost backquote.
;;; Forms at an inner level are rebuilt as QUASIQUOTE, UNQUOTE and
;;; UNQUOTE-SPLICING forms for the inner backquote to expand.
(defun %quasiquote-nested (x depth)
  "The form that builds the backquoted template X, DEPTH backquotes deep."
  (cond ((atom x)
         (if (and (symbolp x) (not (null x)) (not (eq x t))) (list 'quote x) x))
        ((eq (car x) 'quasiquote)
         (list 'list ''quasiquote (%quasiquote-nested (cadr x) (+ depth 1))))
        ((eq (car x) 'unquote)
         (if (= depth 0)
             (cadr x)
             (list 'list ''unquote (%quasiquote-nested (cadr x) (- depth 1)))))
        ((and (consp (car x)) (eq (car (car x)) 'unquote-splicing))
         (if (= depth 0)
             (list 'append (cadr (car x)) (%quasiquote-nested (cdr x) depth))
             (list 'cons
                   (list 'list ''unquote-splicing (%quasiquote-nested (cadr (car x)) (- depth 1)))
                   (%quasiquote-nested (cdr x) depth))))
        (t (list 'cons (%quasiquote-nested (car x) depth) (%quasiquote-nested (cdr x) depth)))))

(%define-macro 'quasiquote
               (lambda (form environment)
                 (declare (ignore environment))
                 (%quasiquote-nested (cadr form) 0)))

(defmacro destructuring-bind (lambda-list expression &body body)
  "Binds the variables of LAMBDA-LIST to the parts of the value of EXPRESSION
and evaluates BODY."
  (let ((whole (gensym "WHOLE"))
        (parsed (%parse-body body nil)))
    `(let* ((,whole ,expression) ,@(%destructuring-bindings lambda-list whole))
       ,@(first parsed)
       ,@(third parsed))))

;;; Functions

(defmacro defun (&environment environment name lambda-list &body body)
  "Defines the function NAME, whose body is in a block named NAME. When NAME
is proclaimed INLINE and the definition is in the null lexical environment, its
lambda expression is kept, at compile time too, for the optimizing compiler
(CLHS 3.2.2.3; design-specification, specification/compiler-ir-v0.md, section
2)."
  (let* ((parsed (%parse-body body t))
         (block-name (if (consp name) (cadr name) name))
         (function `(lambda ,lambda-list ,@(first parsed) (block ,block-name ,@(third parsed)))))
    (cond ((consp name)
           `(progn (%set-setf-function ',(cadr name) ,function) ',name))
          ((and (eq (get name '%inline) 'inline) (%null-lexical-environment-p environment))
           `(progn (eval-when (:compile-toplevel :load-toplevel :execute)
                     (%put ',name '%inline-lambda ',function))
                   (fset ',name ,function) ',name))
          (t `(progn (fset ',name ,function) ',name)))))
(defun %null-lexical-environment-p (environment)
  "True when ENVIRONMENT, an environment of the compiler, binds no variables,
functions, blocks or tags."
  (or (null environment)
      (and (null (environment-variables environment)) (null (environment-functions environment))
           (null (environment-blocks environment)) (null (environment-tags environment)))))
(%wrap-definer 'defun (lambda (form) (%record-form (second form) 'function (%body-documentation (cdddr form)))))

;;; Global variables

(defmacro defvar (name &optional (value nil value-p) documentation)
  "Proclaims NAME special, at compile time too, and sets it to VALUE unless it
is bound."
  `(progn (eval-when (:compile-toplevel) (%put ',name '%special t))
          (%put ',name '%special t)
          ,@(if value-p `((unless (boundp ',name) (setq ,name ,value))) nil)
          ',name))

(defmacro defparameter (name value &optional documentation)
  "Proclaims NAME special, at compile time too, and sets it to VALUE."
  `(progn (eval-when (:compile-toplevel) (%put ',name '%special t))
          (%put ',name '%special t) (setq ,name ,value) ',name))

(defmacro defconstant (name value &optional documentation)
  "Defines NAME as a constant with VALUE, known at compile time too."
  `(progn (eval-when (:compile-toplevel) (%put ',name 'constant t) (setq ,name ,value))
          (%put ',name 'constant t) (setq ,name ,value) ',name))
(%wrap-definer 'defvar (lambda (form) (%record-form (second form) 'variable (fourth form))))
(%wrap-definer 'defparameter (lambda (form) (%record-form (second form) 'variable (fourth form))))
(%wrap-definer 'defconstant (lambda (form) (%record-form (second form) 'variable (fourth form))))

(defconstant lambda-list-keywords
  '(&optional &rest &body &key &allow-other-keys &aux &whole &environment)
  "The lambda list keywords of Core.")

;;; Control

(defmacro return (&optional value) `(return-from nil ,value))

(defmacro prog1 (first &body body)
  (let ((value (gensym "VALUE")))
    `(let ((,value ,first)) ,@body ,value)))

(defmacro prog2 (first second &body body)
  `(progn ,first (prog1 ,second ,@body)))

(defmacro ecase (key &rest clauses)
  "As CASE, but T and OTHERWISE are keys like the others, and when no clause
matches, signals a TYPE-ERROR (CLHS, ECASE)."
  (let ((value (gensym "KEY"))
        (keys (mapcan (lambda (clause) (if (listp (car clause)) (copy-list (car clause)) (list (car clause))))
                      clauses)))
    `(let ((,value ,key))
       (case ,value
         ,@(mapcar (lambda (clause) (cons (if (listp (car clause)) (car clause) (list (car clause))) (cdr clause)))
                   clauses)
         (t (error 'type-error :datum ,value :expected-type '(member ,@keys)))))))

(defmacro psetq (&environment environment &rest pairs)
  "Assigns each variable of PAIRS its value, all values computed first. A
variable that is a symbol macro is assigned as PSETF assigns its expansion
(CLHS, PSETQ)."
  (if (and (fboundp 'psetf) (%psetq-symbol-macro-p pairs environment))
      `(psetf ,@pairs)
      (let ((temporaries (%psetq-temporaries pairs)))
        `(let ,(%psetq-bindings pairs temporaries)
           ,@(%psetq-assignments pairs temporaries)
           nil))))
(defun %psetq-symbol-macro-p (pairs environment)
  "Whether a variable of PAIRS is a symbol macro in ENVIRONMENT."
  (cond ((null pairs) nil)
        ((not (eq (macroexpand-1 (car pairs) environment) (car pairs))) t)
        (t (%psetq-symbol-macro-p (cddr pairs) environment))))
(defun %psetq-temporaries (pairs)
  (if (null pairs) nil (cons (gensym "NEW") (%psetq-temporaries (cddr pairs)))))
(defun %psetq-bindings (pairs temporaries)
  (if (null pairs)
      nil
      (cons (list (car temporaries) (cadr pairs))
            (%psetq-bindings (cddr pairs) (cdr temporaries)))))
(defun %psetq-assignments (pairs temporaries)
  (if (null pairs)
      nil
      (cons `(setq ,(car pairs) ,(car temporaries))
            (%psetq-assignments (cddr pairs) (cdr temporaries)))))

;;; DO and DO*: SEQUENTIAL is true for DO*.
(defun %do-expansion (bindings end body sequential)
  (let* ((parsed (%parse-body body nil))
         (top (gensym "TOP"))
         (steps (%do-steps bindings)))
    `(block nil
       (,(if sequential 'let* 'let)
        ,(mapcar (lambda (binding)
                   (if (consp binding) (list (car binding) (cadr binding)) binding))
                 bindings)
        ,@(first parsed)
        (tagbody
           ,top
           (if ,(car end) (return-from nil (progn ,@(cdr end))) nil)
           ,@(third parsed)
           ,(if steps (cons (if sequential 'setq 'psetq) steps) nil)
           (go ,top))))))
(defun %do-steps (bindings)
  (cond ((null bindings) nil)
        ((and (consp (car bindings)) (cddr (car bindings)))
         (list* (car (car bindings)) (caddr (car bindings)) (%do-steps (cdr bindings))))
        (t (%do-steps (cdr bindings)))))

(defmacro do (bindings end &body body) (%do-expansion bindings end body nil))
(defmacro do* (bindings end &body body) (%do-expansion bindings end body t))

(defmacro dolist ((variable list &optional result) &body body)
  "Evaluates BODY with VARIABLE bound to each element of LIST."
  (let ((rest (gensym "REST"))
        (parsed (%parse-body body nil)))
    `(do ((,rest ,list (cdr ,rest)))
         ;; The declarations of the body also apply to RESULT (CLHS, DOLIST).
         ((null ,rest) (let ((,variable nil)) ,@(first parsed) ,variable ,result))
       (let ((,variable (car ,rest)))
         ,@(first parsed)
         (tagbody ,@(third parsed))))))

(defmacro dotimes ((variable count &optional result) &body body)
  "Evaluates BODY with VARIABLE bound to each integer from 0 below COUNT."
  (let ((limit (gensym "LIMIT"))
        (parsed (%parse-body body nil)))
    ;; The implicit block named NIL surrounds COUNT too (CLHS, DOTIMES).
    `(block nil
       (let ((,limit ,count))
         (do ((,variable 0 (+ ,variable 1)))
             ((>= ,variable ,limit) ,result)
           ,@(first parsed)
           (tagbody ,@(third parsed)))))))

(defmacro loop (&body body)
  "The simple LOOP: evaluates BODY repeatedly, in a block named NIL."
  (let ((top (gensym "TOP")))
    `(block nil (tagbody ,top (progn ,@body) (go ,top)))))

;;; Multiple values

(defmacro multiple-value-bind (variables form &body body)
  (let ((ignore (gensym "IGNORE")))
    `(multiple-value-call (lambda (&optional ,@variables &rest ,ignore) ,@body) ,form)))

(defmacro multiple-value-list (form) `(multiple-value-call #'list ,form))

(defmacro multiple-value-setq (variables form)
  (let ((temporaries (mapcar (lambda (variable) (gensym "VALUE")) variables)))
    `(multiple-value-bind ,temporaries ,form
       ,@(%setq-each variables temporaries)
       ,(car temporaries))))
(defun %setq-each (variables values)
  (if (null variables)
      nil
      (cons `(setq ,(car variables) ,(car values)) (%setq-each (cdr variables) (cdr values)))))

(defmacro nth-value (n form) `(nth ,n (multiple-value-list ,form)))

;;; Places

;;; A setf expander is a function of the arguments of the place form and the
;;; form of the new value, which returns the form that stores the value and
;;; returns it. Places without one store with their setf function.
(defun %set-setf-expander (name expander) (%put name 'setf-expander expander) name)

(defun macroexpand-1 (form &optional environment)
  "Expands FORM once if it is a macro form; returns the expansion and whether
FORM was expanded."
  (let ((expander (and (consp form) (symbolp (car form)) (get (car form) '%macro-function))))
    (if expander
        (values (funcall expander form environment) t)
        (values form nil))))

(defun macroexpand (form &optional environment)
  "Expands FORM until it is not a macro form."
  (multiple-value-bind (expansion expanded) (macroexpand-1 form environment)
    (if expanded
        (values (macroexpand expansion environment) t)
        (values form nil))))

;;; The form that stores the value of VALUE in PLACE and returns it.
(defun %setf-expansion (place value)
  (cond ((symbolp place) `(setq ,place ,value))
        ((get (car place) 'setf-expander)
         (funcall (get (car place) 'setf-expander) (cdr place) value))
        ((get (car place) '%macro-function)
         (%setf-expansion (macroexpand-1 place) value))
        (t `(funcall (%setf-function ',(car place)) ,value ,@(cdr place)))))

(defmacro setf (&rest pairs)
  "Stores each value of PAIRS in its place, in order, and returns the last."
  (cond ((null pairs) nil)
        ((null (cddr pairs)) (%setf-expansion (car pairs) (cadr pairs)))
        (t `(progn ,@(%setf-pairs pairs)))))
(defun %setf-pairs (pairs)
  (if (null pairs)
      nil
      (cons (%setf-expansion (car pairs) (cadr pairs)) (%setf-pairs (cddr pairs)))))

;;; Returns, as five values, the temporary variables of PLACE, their value
;;; forms, the variables of the new values, the form that stores them and the
;;; form that reads the place.
(defun get-setf-expansion (place &optional environment)
  (cond ((symbolp place)
         (let ((store (gensym "NEW")))
           (values nil nil (list store) `(setq ,place ,store) place)))
        ((and (get (car place) '%macro-function) (not (get (car place) 'setf-expander)))
         (get-setf-expansion (macroexpand-1 place environment) environment))
        (t
         (let ((temporaries (mapcar (lambda (argument) (gensym "ARGUMENT")) (cdr place)))
               (store (gensym "NEW")))
           (values temporaries (cdr place) (list store)
                   (%setf-expansion (cons (car place) temporaries) store)
                   (cons (car place) temporaries))))))

;;; The form that binds the temporaries of PLACE and evaluates the form that
;;; UPDATE returns from the form reading the place, storing its value.
(defun %modify-place (place update)
  (multiple-value-bind (temporaries values stores setter getter) (get-setf-expansion place)
    `(let* (,@(%binding-pairs temporaries values)
            (,(car stores) ,(funcall update getter)))
       ,setter)))
(defun %binding-pairs (variables values)
  (if (null variables)
      nil
      (cons (list (car variables) (car values)) (%binding-pairs (cdr variables) (cdr values)))))

(defmacro incf (place &optional (delta 1))
  (%modify-place place (lambda (getter) `(+ ,getter ,delta))))
(defmacro decf (place &optional (delta 1))
  (%modify-place place (lambda (getter) `(- ,getter ,delta))))
(defmacro push (object place)
  (let ((value (gensym "OBJECT")))
    `(let ((,value ,object))
       ,(%modify-place place (lambda (getter) `(cons ,value ,getter))))))
(defmacro pushnew (object place)
  (let ((value (gensym "OBJECT")))
    `(let ((,value ,object))
       ,(%modify-place place (lambda (getter)
                               `(if (member ,value ,getter) ,getter (cons ,value ,getter)))))))
(defmacro pop (place)
  (multiple-value-bind (temporaries values stores setter getter) (get-setf-expansion place)
    (let ((list (gensym "LIST")))
      `(let* (,@(%binding-pairs temporaries values)
              (,list ,getter)
              (,(car stores) (cdr ,list)))
         ,setter
         (car ,list)))))

(defun %prog-expansion (binder bindings body)
  "The expansion of PROG or PROG*: BINDER of BINDINGS, with the declarations
at the head of BODY, around a TAGBODY of the rest, in a block named NIL."
  (let ((declarations nil))
    (loop (unless (and (consp (car body)) (eq (car (car body)) 'declare)) (return))
          (push (pop body) declarations))
    `(block nil (,binder ,bindings ,@(nreverse declarations) (tagbody ,@body)))))

(defmacro prog (bindings &body body)
  "Binds BINDINGS in parallel, and runs BODY as a TAGBODY in a block named NIL."
  (%prog-expansion 'let bindings body))

(defmacro prog* (bindings &body body)
  "Binds BINDINGS in sequence, and runs BODY as a TAGBODY in a block named NIL."
  (%prog-expansion 'let* bindings body))

;;; The places of the conses, symbols and lists.
(%set-setf-expander 'car (lambda (arguments value) `(%set-car ,(car arguments) ,value)))
(%set-setf-expander 'cdr (lambda (arguments value) `(%set-cdr ,(car arguments) ,value)))
(%set-setf-expander 'first (lambda (arguments value) `(%set-car ,(car arguments) ,value)))
(%set-setf-expander 'rest (lambda (arguments value) `(%set-cdr ,(car arguments) ,value)))
(%set-setf-expander 'caar (lambda (arguments value) `(%set-car (car ,(car arguments)) ,value)))
(%set-setf-expander 'cadr (lambda (arguments value) `(%set-car (cdr ,(car arguments)) ,value)))
(%set-setf-expander 'cdar (lambda (arguments value) `(%set-cdr (car ,(car arguments)) ,value)))
(%set-setf-expander 'cddr (lambda (arguments value) `(%set-cdr (cdr ,(car arguments)) ,value)))
(%set-setf-expander 'second (lambda (arguments value) `(%set-car (cdr ,(car arguments)) ,value)))
(%set-setf-expander 'third
                    (lambda (arguments value) `(%set-car (cddr ,(car arguments)) ,value)))
(%set-setf-expander 'nth
                    (lambda (arguments value)
                      `(%set-car (nthcdr ,(car arguments) ,(cadr arguments)) ,value)))
(%set-setf-expander 'symbol-value
                    (lambda (arguments value) `(set ,(car arguments) ,value)))
(%set-setf-expander 'symbol-function
                    (lambda (arguments value) `(%fset-value ,(car arguments) ,value)))
(%set-setf-expander 'symbol-plist
                    (lambda (arguments value) `(%set-symbol-plist ,(car arguments) ,value)))
(defun %set-symbol-plist (symbol plist) (%object-set (%check-symbol symbol) 3 plist) plist)
(defun remprop (symbol indicator)
  "Removes the property INDICATOR of SYMBOL; true when it was present."
  (let ((plist (symbol-plist symbol)))
    (cond ((null plist) nil)
          ((eq (car plist) indicator) (%set-symbol-plist symbol (cddr plist)) t)
          (t (do ((previous (cdr plist) (cddr previous)))
                 ((null (cdr previous)) nil)
               (when (eq (cadr previous) indicator)
                 (setf (cdr previous) (cdddr previous))
                 (return t)))))))
(%set-setf-expander 'get
                    (lambda (arguments value)
                      ;; A default is evaluated, after the symbol and the
                      ;; indicator, and ignored (CLHS, GET).
                      (if (cddr arguments)
                          (let ((symbol (gensym "SYMBOL")) (indicator (gensym "INDICATOR")))
                            `(let* ((,symbol ,(car arguments)) (,indicator ,(cadr arguments)))
                               ,(caddr arguments)
                               (%put-value ,symbol ,indicator ,value)))
                          `(%put-value ,(car arguments) ,(cadr arguments) ,value))))

(defun %fset-value (symbol function) (fset (%check-symbol symbol) function) function)

;;; Sets the property INDICATOR of SYMBOL to VALUE, in place when it exists.
(defun %put-value (symbol indicator value)
  (%check-symbol symbol)
  (let ((cell (%plist-cell (symbol-plist symbol) indicator)))
    (if cell
        (setf (car cell) value)
        (%put symbol indicator value))))

;;; LAMBDA is a macro as well as the head of a lambda expression (CLHS, LAMBDA):
;;; (LAMBDA ...) is (FUNCTION (LAMBDA ...)).
(defmacro lambda (lambda-list &body body)
  "The function of LAMBDA-LIST and BODY: (FUNCTION (LAMBDA LAMBDA-LIST . BODY))."
  `(function (lambda ,lambda-list ,@body)))
