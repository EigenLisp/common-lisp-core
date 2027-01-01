;;;; 01-compiler.lisp
;;;; The compiler of EigenLisp Core: from Common Lisp to VLM bytecode.
;;;;
;;;; Copyright (c) 2026 The EigenLisp Contributors. MIT License.
;;;;
;;;; The compiler is written in the language of the bootstrap layer, so that the
;;;; seed can run it, and it then compiles itself. It works in three passes:
;;;;
;;;; 1. Conversion: macros are expanded and each form becomes a node, a list
;;;;    headed by a keyword. The lexical environment is resolved here, and the
;;;;    conversion records which variables are referenced by inner functions
;;;;    (captured) or assigned, and which exits from BLOCK and TAGBODY must be
;;;;    non-local.
;;;; 2. Generation: each node is translated into VLM instructions, in one of
;;;;    four contexts: :EFFECT (no value), :VALUE (one value on the stack),
;;;;    :MULTIPLE (the primary value on the stack and the count of values in
;;;;    the values area) and :TAIL (the function returns). Captured variables
;;;;    that are assigned live in boxes, conses whose car is the value.
;;;; 3. Assembly: the instructions are encoded with the table of instructions
;;;;    of the VLM, *VLM-INSTRUCTIONS*, into a code object.

;;; Records: simple vectors of fixed size.

(defun make-record (size)
  "A new record of SIZE fields, each NIL: a simple vector."
  (%make-simple-vector size))
(defun record-ref (record index)
  "The field INDEX of RECORD."
  (%object-ref record (+ index 1)))
(defun record-set (record index value)
  "Sets the field INDEX of RECORD to VALUE."
  (%object-set record (+ index 1) value))

;;; A variable: 0 name, 1 owning function, 2 special, 3 captured, 4 assigned,
;;; 5 local index, 6 declarations (a property list of :TYPE, :IGNORE,
;;; :IGNORABLE and :DYNAMIC-EXTENT).
(defun make-variable (name function special)
  "A new variable record of NAME, owned by FUNCTION, which is special when
SPECIAL is true."
  (let ((variable (make-record 7)))
    (record-set variable 0 name)
    (record-set variable 1 function)
    (record-set variable 2 special)
    variable))
(defun variable-name (variable)
  "The name of VARIABLE."
  (record-ref variable 0))
(defun variable-function (variable)
  "The function record that owns VARIABLE."
  (record-ref variable 1))
(defun variable-special-p (variable)
  "True when VARIABLE is bound specially."
  (record-ref variable 2))
(defun variable-captured-p (variable)
  "True when VARIABLE is referenced from a function other than its owner."
  (record-ref variable 3))
(defun variable-assigned-p (variable)
  "True when VARIABLE is assigned after its binding."
  (record-ref variable 4))
(defun variable-local (variable)
  "The index of the local of its function that holds VARIABLE."
  (record-ref variable 5))
(defun variable-declarations (variable)
  "The declarations bound to VARIABLE: a property list of :TYPE, :IGNORE,
:IGNORABLE and :DYNAMIC-EXTENT."
  (record-ref variable 6))
(defun variable-declare (variable key value)
  "Records the declaration KEY of VARIABLE with VALUE. Two type declarations
combine as their intersection (CLHS 3.3.4)."
  (let ((old (variable-declared variable key)))
    (record-set variable 6 (cons key (cons (if (and old (eq key :type)) (list 'and old value) value)
                                           (variable-declarations variable))))))
(defun variable-declared (variable key)
  "The value of the declaration KEY of VARIABLE, or NIL."
  (%property-of (variable-declarations variable) key))
(defun %property-of (plist key)
  "The value of KEY in the property list PLIST, or NIL."
  (cond ((null plist) nil)
        ((eq (car plist) key) (cadr plist))
        (t (%property-of (cddr plist) key))))
(defun variable-boxed-p (variable)
  "True when VARIABLE lives in a box: it is both captured and assigned."
  (and (variable-captured-p variable) (variable-assigned-p variable)))

;;; A function being compiled: 0 parent, 1 parameters, 2 body, 3 free
;;; variables, 4 name, 5 instructions (most recent first), 6 constants, 7
;;; number of locals, 8 stack depth, 9 dynamic entries (innermost first), 10
;;; minimum and maximum argument counts, 11 the declarations in effect in its
;;; body, as entries of an environment.
(defun make-function-record (parent name)
  "A new function record for a function named NAME within the function record
PARENT, or NIL at top level."
  (let ((function (make-record 12)))
    (record-set function 0 parent)
    (record-set function 4 name)
    (record-set function 7 0)
    (record-set function 8 0)
    function))
(defun function-parent (function)
  "The function record within which FUNCTION is defined, or NIL."
  (record-ref function 0))
(defun function-free (function)
  "The variables of outer functions that FUNCTION references, in order of first
reference."
  (record-ref function 3))
(defun function-declarations (function)
  "The declarations in effect in the body of FUNCTION: entries of an
environment, innermost first, as WITH-FUNCTION-DECLARATIONS makes them."
  (record-ref function 11))

;;; A block: 0 name, 1 owning function, 2 non-local, 3 tag variable, 4
;;; barriers, 5 end label, 6 context, 7 stack depth, 8 dynamic entries.
;;; A tagbody: 0 owning function, 1 non-local, 2 tag variable, 3 barriers, 4
;;; labels, 5 stack depth, 6 dynamic entries, 7 handler label.
(defun make-block (name function barriers)
  "A new block record for the BLOCK named NAME in FUNCTION, within BARRIERS."
  (let ((block (make-record 10)))
    (record-set block 0 name)
    (record-set block 1 function)
    (record-set block 4 barriers)
    block))
(defun make-tagbody (function barriers)
  "A new tagbody record for a TAGBODY in FUNCTION, within BARRIERS."
  (let ((tagbody (make-record 8)))
    (record-set tagbody 0 function)
    (record-set tagbody 3 barriers)
    tagbody))

;;; Environments: (variables functions blocks tags function barriers
;;; declarations). An entry of variables is (name . variable), (name :special)
;;; or (name :symbol-macro expansion); of functions, (name . variable) for a
;;; local function or (name :macro expander); of declarations, the free
;;; declarations in effect, innermost first: (:inline name), (:notinline
;;; name), (:ftype type name), (:optimize quality value), or (:type type name
;;; binding), where BINDING is the entry of variables for NAME where the
;;; declaration is made, or NIL.

(defun make-environment (variables functions blocks tags function barriers declarations)
  "An environment of the given fields."
  (list variables functions blocks tags function barriers declarations))
(defun environment-variables (environment)
  "The entries of variables and symbol macros of ENVIRONMENT, innermost first."
  (first environment))
(defun environment-functions (environment)
  "The entries of local functions and macros of ENVIRONMENT, innermost first."
  (second environment))
(defun environment-blocks (environment)
  "The entries of blocks of ENVIRONMENT, innermost first, each (name . block)."
  (third environment))
(defun environment-tags (environment)
  "The entries of tags of ENVIRONMENT, innermost first, each (tag tagbody
index)."
  (nth 3 environment))
(defun environment-function (environment)
  "The function record being compiled in ENVIRONMENT."
  (nth 4 environment))
(defun environment-barriers (environment)
  "The barriers of ENVIRONMENT: the forms between it and the start of its
function that a local exit cannot cross."
  (nth 5 environment))
(defun environment-declarations (environment)
  "The free declarations in effect in ENVIRONMENT, innermost first."
  (nth 6 environment))
(defun extend-variables (environment entries)
  "ENVIRONMENT with ENTRIES before its variables."
  (make-environment (append entries (environment-variables environment))
                    (environment-functions environment) (environment-blocks environment)
                    (environment-tags environment) (environment-function environment)
                    (environment-barriers environment) (environment-declarations environment)))
(defun extend-functions (environment entries)
  "ENVIRONMENT with ENTRIES before its functions."
  (make-environment (environment-variables environment)
                    (append entries (environment-functions environment))
                    (environment-blocks environment) (environment-tags environment)
                    (environment-function environment) (environment-barriers environment)
                    (environment-declarations environment)))
(defun extend-blocks (environment entries)
  "ENVIRONMENT with ENTRIES before its blocks."
  (make-environment (environment-variables environment) (environment-functions environment)
                    (append entries (environment-blocks environment))
                    (environment-tags environment) (environment-function environment)
                    (environment-barriers environment) (environment-declarations environment)))
(defun extend-tags (environment entries)
  "ENVIRONMENT with ENTRIES before its tags."
  (make-environment (environment-variables environment) (environment-functions environment)
                    (environment-blocks environment)
                    (append entries (environment-tags environment))
                    (environment-function environment) (environment-barriers environment)
                    (environment-declarations environment)))
(defun extend-declarations (environment entries)
  "ENVIRONMENT with ENTRIES before its declarations."
  (make-environment (environment-variables environment) (environment-functions environment)
                    (environment-blocks environment) (environment-tags environment)
                    (environment-function environment) (environment-barriers environment)
                    (append entries (environment-declarations environment))))
(defun with-function (environment function)
  "ENVIRONMENT in which FUNCTION is the function being compiled."
  (make-environment (environment-variables environment) (environment-functions environment)
                    (environment-blocks environment) (environment-tags environment)
                    function (environment-barriers environment)
                    (environment-declarations environment)))
(defun with-barrier (environment)
  "ENVIRONMENT with a barrier before its barriers."
  (make-environment (environment-variables environment) (environment-functions environment)
                    (environment-blocks environment) (environment-tags environment)
                    (environment-function environment)
                    (cons (list :barrier) (environment-barriers environment))
                    (environment-declarations environment)))

;;; Records the reference to VARIABLE from the function of ENVIRONMENT: a
;;; variable of an outer function is captured, and is free in every function
;;; from the current one out to its owner.
(defun note-reference (variable environment)
  "Records a reference to VARIABLE from the function of ENVIRONMENT: when that
is not the owner of VARIABLE, the variable is captured, and free in every
function from there out to its owner."
  (let ((owner (variable-function variable)))
    (unless (eq owner (environment-function environment))
      (record-set variable 3 t)
      (note-free variable (environment-function environment) owner))))
(defun note-free (variable function owner)
  "Makes VARIABLE free in FUNCTION and in each enclosing function out to OWNER,
which is excluded."
  (unless (eq function owner)
    (unless (memq variable (function-free function))
      (record-set function 3 (append (function-free function) (list variable))))
    (note-free variable (function-parent function) owner)))

(defun special-declared-p (symbol)
  "True when SYMBOL is proclaimed special."
  (get symbol '%special))

;;; Declarations: returns the symbols declared special in the declarations at
;;; the head of BODY, and the body without them (and without a documentation
;;; string, when ALLOW-DOCUMENTATION is true and more forms follow it).
(defun body-specials (body)
  "The symbols declared special by the declarations at the head of BODY, which
has no documentation string."
  (%body-specials body nil))
(defun %body-specials (body specials)
  "SPECIALS with the symbols declared special at the head of BODY added."
  (cond ((and (consp (car body)) (eq (car (car body)) 'declare))
         (%body-specials (cdr body) (append (%declaration-specials (cdr (car body))) specials)))
        (t specials)))
(defun %declaration-specials (specifiers)
  "The symbols that the SPECIAL declarations among the declaration SPECIFIERS
name."
  (cond ((null specifiers) nil)
        ((and (consp (car specifiers)) (eq (car (car specifiers)) 'special))
         (append (cdr (car specifiers)) (%declaration-specials (cdr specifiers))))
        (t (%declaration-specials (cdr specifiers)))))
(defun body-forms (body allow-documentation)
  "BODY without its leading declarations, or without its documentation string
too when ALLOW-DOCUMENTATION is true and more forms follow it."
  (cond ((and (consp (car body)) (eq (car (car body)) 'declare))
         (body-forms (cdr body) allow-documentation))
        ((and allow-documentation (stringp (car body)) (cdr body))
         (body-forms (cdr body) nil))
        (t body)))

;;; Declarations kept for the optimizing compiler (design-specification,
;;; specification/compiler-ir-v0.md, section 2). The current compiler obeys
;;; only SPECIAL; the others are recorded: bound declarations on variable
;;; records, free ones in the environment.

(defun body-declarations (body allow-documentation)
  "The declaration specifiers at the head of BODY, in order, past a
documentation string when ALLOW-DOCUMENTATION is true and more forms follow it."
  (cond ((and (consp (car body)) (eq (car (car body)) 'declare))
         (append (cdr (car body)) (body-declarations (cdr body) allow-documentation)))
        ((and allow-documentation (stringp (car body)) (cdr body))
         (body-declarations (cdr body) nil))
        (t nil)))

(defun %type-declaration (specifier)
  "When the declaration SPECIFIER declares the types of variables, (type .
names), from TYPE or from its abbreviation (CLHS 3.3.3.1); otherwise NIL."
  (let ((identifier (car specifier)))
    (cond ((eq identifier 'type) (cons (cadr specifier) (cddr specifier)))
          ((memq identifier '(special ftype inline notinline ignore ignorable dynamic-extent
                              optimize declaration))
           nil)
          ((and (symbolp identifier) (get identifier '%declaration-identifier)) nil)
          (t (cons identifier (cdr specifier))))))

(defun %declaration-key (identifier)
  "The key under which a variable records the declaration IDENTIFIER."
  (case identifier
    ((ignore) :ignore)
    ((ignorable) :ignorable)
    (t :dynamic-extent)))

(defun declare-variables (bound specifiers)
  "Records on the variables of BOUND, an alist from the names of the variables
that a form binds to their records, the declarations of SPECIFIERS bound to
them: TYPE, IGNORE, IGNORABLE and DYNAMIC-EXTENT. A local function is named as
(FUNCTION name)."
  (dolist (specifier specifiers)
    (let ((types (%type-declaration specifier)))
      (cond (types
             (dolist (name (cdr types))
               (let ((entry (assoc-equal name bound)))
                 (when entry (variable-declare (cdr entry) :type (car types))))))
            ((memq (car specifier) '(ignore ignorable dynamic-extent))
             (dolist (name (cdr specifier))
               (let ((entry (assoc-equal name bound)))
                 (when entry (variable-declare (cdr entry) (%declaration-key (car specifier)) t)))))))))

(defun with-function-declarations (environment specifiers)
  "ENVIRONMENT with the free declarations of SPECIFIERS about functions and
compilation in effect: FTYPE, INLINE, NOTINLINE and OPTIMIZE."
  (let ((entries nil))
    (dolist (specifier specifiers)
      (case (car specifier)
        ((inline notinline)
         (dolist (name (cdr specifier))
           (setq entries (cons (list (if (eq (car specifier) 'inline) :inline :notinline) name) entries))))
        ((ftype)
         (dolist (name (cddr specifier))
           (setq entries (cons (list :ftype (cadr specifier) name) entries))))
        ((optimize)
         (dolist (quality (cdr specifier))
           (setq entries (cons (if (consp quality)
                                   (list :optimize (car quality) (cadr quality))
                                   (list :optimize quality 3))
                               entries))))))
    (if entries (extend-declarations environment entries) environment)))

(defun with-type-declarations (environment specifiers bound)
  "ENVIRONMENT with the free type declarations of SPECIFIERS in effect: those
of the variables not in BOUND, the alist of the variables the form binds. Each
names the binding visible in ENVIRONMENT, so that it applies to no other."
  (let ((entries nil))
    (dolist (specifier specifiers)
      (let ((types (%type-declaration specifier)))
        (when types
          (dolist (name (cdr types))
            (unless (or (consp name) (assoc-equal name bound))
              (setq entries (cons (list :type (car types) name
                                        (assq name (environment-variables environment)))
                                  entries)))))))
    (if entries (extend-declarations environment entries) environment)))

(defun declared-types (symbol environment)
  "The types declared free in ENVIRONMENT for the binding of SYMBOL visible
there."
  (let ((binding (assq symbol (environment-variables environment)))
        (types nil))
    (dolist (entry (environment-declarations environment))
      (when (and (eq (car entry) :type) (eq (caddr entry) symbol) (eq (cadddr entry) binding))
        (setq types (cons (cadr entry) types))))
    types))

(defun with-declared-types (node symbol environment)
  "NODE, a reference to or a value stored in the variable SYMBOL, within a
:THE node of the types declared free for its binding in ENVIRONMENT, if any
(CLHS 3.3.4: such a declaration affects the references in its scope)."
  (let ((types (declared-types symbol environment)))
    (cond ((null types) node)
          ((null (cdr types)) (list :the (car types) node))
          (t (list :the (cons 'and types) node)))))

(defun strip-the (node)
  "NODE without the :THE nodes around it."
  (if (eq (car node) :the) (strip-the (caddr node)) node))

;;; Calls of global functions (compiler-ir-v0, section 2, item 3).

(%put '*%file-functions* '%special t)
;;; The names of the functions defined so far in the file COMPILE-FILE
;;; compiles, while it runs.
(setq *%file-functions* nil)

(defun standard-name-p (symbol)
  "True when SYMBOL is in the package COMMON-LISP, which is the home package of
CAR; the conversion runs before that package can be found by name."
  (let ((package (%object-ref symbol 4)))
    (and package (eq package (%object-ref 'car 4)))))

(defun declared-inlining (name environment)
  "The INLINE or NOTINLINE declaration in effect for the global function NAME in
ENVIRONMENT, as :INLINE or :NOTINLINE, or NIL: a local declaration, else a
proclamation."
  (let ((local (%find-declaration (environment-declarations environment) name)))
    (cond (local (car local))
          ((eq (get name '%inline) 'inline) :inline)
          ((eq (get name '%inline) 'notinline) :notinline)
          (t nil))))
(defun %find-declaration (entries name)
  "The first entry of ENTRIES that declares NAME INLINE or NOTINLINE."
  (cond ((null entries) nil)
        ((and (memq (car (car entries)) '(:inline :notinline)) (eq (cadr (car entries)) name))
         (car entries))
        (t (%find-declaration (cdr entries) name))))

(defun declared-ftype (name environment)
  "The FTYPE declared for the global function NAME in ENVIRONMENT, or
proclaimed for it, or NIL."
  (let ((type nil))
    (dolist (entry (environment-declarations environment))
      (when (and (null type) (eq (car entry) :ftype) (eq (caddr entry) name))
        (setq type (cadr entry))))
    (or type (get name '%ftype))))

(defun call-assumptions (name environment)
  "What may be assumed of the global function NAME at a call in ENVIRONMENT, by
the standard: a list of :STANDARD (CLHS 11.1.2.1.2, item 2), :SAME-FILE and
:INLINE (CLHS 3.2.2.3), and :DECLARED, for an FTYPE; or (:GLOBAL) when none
holds."
  (let ((inlining (declared-inlining name environment))
        (assumptions nil))
    (when (declared-ftype name environment) (setq assumptions (cons :declared assumptions)))
    (when (and (eq inlining :inline) (get name '%inline-lambda))
      (setq assumptions (cons :inline assumptions)))
    (when (and (not (eq inlining :notinline)) (memq name *%file-functions*))
      (setq assumptions (cons :same-file assumptions)))
    (when (standard-name-p name) (setq assumptions (cons :standard assumptions)))
    (or assumptions (list :global))))

;;; Macros

(defun local-macro (name environment)
  "The expander of the local macro NAME in ENVIRONMENT, or NIL."
  (let ((entry (assq name (environment-functions environment))))
    (and entry (consp (cdr entry)) (eq (cadr entry) :macro) (caddr entry))))
(defun local-function-p (name environment)
  "True when NAME names a local function, not a macro, in ENVIRONMENT."
  (let ((entry (assq name (environment-functions environment))))
    (and entry (not (and (consp (cdr entry)) (eq (cadr entry) :macro))))))
(defun find-macro (name environment)
  "The expander of the macro NAME in ENVIRONMENT, local or global, or NIL when
NAME names a local function or no macro."
  (cond ((local-function-p name environment) nil)
        ((local-macro name environment))
        (t (get name '%macro-function))))
(defun symbol-macro-entry (name environment)
  "The entry of the local symbol macro NAME in ENVIRONMENT, or NIL when NAME is
not one there."
  (let ((entry (assq name (environment-variables environment))))
    (and entry (consp (cdr entry)) (eq (cadr entry) :symbol-macro) entry)))

;;; Conversion

(defun %special-form-p (symbol)
  "True when SYMBOL is an operator that the conversion handles itself: a
special operator, or LAMBDA or VALUES."
  (memq symbol '(quote function if progn let let* setq block return-from tagbody go
                 catch throw unwind-protect flet labels macrolet symbol-macrolet
                 multiple-value-call multiple-value-prog1 progv the locally eval-when
                 load-time-value values lambda)))

(defun convert (form environment)
  "The node of FORM in ENVIRONMENT, after macroexpansion."
  (cond ((symbolp form) (convert-symbol form environment))
        ((atom form) (list :constant form))
        ((symbolp (car form)) (convert-compound form environment))
        ((and (consp (car form)) (eq (car (car form)) 'lambda))
         (list :call (convert-lambda (car form) environment nil)
               (convert-list (cdr form) environment)))
        (t (error "Illegal function call:" form))))

(defun convert-list (forms environment)
  "The nodes of FORMS in ENVIRONMENT."
  (mapcar (lambda (form) (convert form environment)) forms))

(defun convert-body (forms environment)
  "The node of the body FORMS in ENVIRONMENT: NIL when there are none, the node
of the form when there is one, else a :PROGN node."
  (cond ((null forms) (list :constant nil))
        ((null (cdr forms)) (convert (car forms) environment))
        (t (list :progn (convert-list forms environment)))))

(defun convert-symbol (symbol environment)
  "The node of a reference to the variable or symbol macro SYMBOL."
  (cond ((or (null symbol) (eq symbol t)) (list :constant symbol))
        ((%keywordp symbol) (list :constant symbol))
        (t (with-declared-types (%convert-variable symbol environment) symbol environment))))
(defun %convert-variable (symbol environment)
  "The node of a reference to the variable or symbol macro SYMBOL, without the
types declared free for it."
  (cond (t (let ((entry (assq symbol (environment-variables environment))))
             (cond ((and (null entry) (get symbol '%symbol-macro))
                    ;; A global symbol macro of DEFINE-SYMBOL-MACRO.
                    (convert (car (get symbol '%symbol-macro)) environment))
                   ((null entry) (list :special symbol))
                   ((and (consp (cdr entry)) (eq (cadr entry) :special)) (list :special symbol))
                   ((and (consp (cdr entry)) (eq (cadr entry) :symbol-macro))
                    (convert (caddr entry) environment))
                   ((variable-special-p (cdr entry)) (list :special symbol))
                   (t (note-reference (cdr entry) environment)
                      (list :variable (cdr entry))))))))

(defun %keywordp (symbol)
  "True when SYMBOL is a keyword: until the packages of Core exist, a symbol
whose name begins with a colon."
  (let ((name (%object-ref symbol 0)))
    (and (stringp name) (> (%object-ref name 0) 0) (= (%raw-ref32 name 0) 58))))

(defun convert-compound (form environment)
  "The node of the compound FORM: a special form, a macro form, a call of a
local function, an inline primitive or a call of a global function."
  (let ((head (car form)))
    (cond ((%special-form-p head) (convert-special form environment))
          ((find-macro head environment)
           (convert (funcall (find-macro head environment) form environment) environment))
          ((local-function-p head environment)
           (list :call (convert-function-name head environment)
                 (convert-list (cdr form) environment)))
          ((assq head *inline-primitives*)
           (convert-primitive form environment))
          (t (list :call (list :global-function head)
                   (convert-list (cdr form) environment)
                   (call-assumptions head environment))))))

(defun convert-function-name (name environment)
  "The node of the function named by the symbol NAME: the variable of a local
function, or a :GLOBAL-FUNCTION node."
  (let ((entry (assq name (environment-functions environment))))
    (if (and entry (not (and (consp (cdr entry)) (eq (cadr entry) :macro))))
        (progn (note-reference (cdr entry) environment)
               (list :variable (cdr entry)))
        (list :global-function name))))

;;; Inline primitives: (name argument-count instruction). The instruction pops
;;; the arguments, pushed in order, and pushes the result.
(setq *inline-primitives*
      '((car 1 car) (cdr 1 cdr) (cons 2 cons) (eq 2 eq)
        (%fixnum-add 2 fixnum-add) (%fixnum-sub 2 fixnum-sub) (%fixnum-mul 2 fixnum-mul)
        (%fixnum-less 2 fixnum-lt-s) (%fixnum-less-equal 2 fixnum-le-s)
        (%fixnum-equal 2 fixnum-eq) (%fixnum-logand 2 fixnum-log-and)
        (%fixnum-logior 2 fixnum-log-or) (%fixnum-logxor 2 fixnum-log-xor)
        (%fixnum-shift 2 fixnum-shift)
        (%tag-of 1 tag-of) (%widetag-of 1 widetag-of) (%allocate-object 3 allocate-object)
        (%object-ref 2 object-ref) (%object-set 3 object-set)
        (%raw-ref8 2 raw-ref8) (%raw-set8 3 raw-set8) (%raw-ref32 2 raw-ref32)
        (%raw-set32 3 raw-set32) (%make-character 1 make-character)
        (%character-code 1 character-code) (%make-code 2 make-code)
        (%install-code 4 install-code) (%copy-octets 5 copy-octets) (%code-objects 1 code-objects)
        (%symbol-value 1 symbol-value) (%set-symbol-value 2 set-symbol-value)
        (%write-octets 4 write-octets) (%read-octets 4 read-octets)
        (%open-file 2 open-file) (%close-file 1 close-file)
        (%double-from-fixnum 1 double-from-fixnum) (%double-truncate 1 double-truncate)
        (%double-add 2 double-fadd) (%double-sub 2 double-fsub) (%double-mul 2 double-fmul)
        (%double-div 2 double-fdiv) (%double-sqrt 1 double-sqrt)
        (%double-less 2 double-flt) (%double-less-equal 2 double-fle)
        (%double-equal 2 double-feq) (%double-from-bits 2 double-from-bits)
        (%bind 2 (bind push-nil)) (%unbind-one 0 ((unbind 1) push-nil))
        (%unbound 0 push-unbound) (%values-list 1 values-list) (%save-image 2 save-image) (%apply-list 2 apply-list)
        (%os-file-seek 3 file-seek) (%os-file-status 2 file-status) (%os-delete-file 1 delete-file)
        (%os-rename-file 2 rename-file) (%os-make-directory 1 make-directory)
        (%os-remove-directory 1 remove-directory) (%os-open-directory 1 open-directory)
        (%os-read-directory 2 read-directory) (%os-close-directory 1 close-directory)
        (%os-current-directory 1 current-directory) (%os-change-directory 1 change-directory)
        (%os-clock 1 clock) (%os-sleep 1 sleep) (%os-argument-count 0 process-argument-count)
        (%os-argument 2 process-argument) (%os-environment-count 0 environment-count)
        (%os-environment-entry 2 environment-entry) (%os-make-pipe 1 make-pipe) (%os-spawn 6 spawn)
        (%os-wait-process 1 wait-process) (%os-poll-process 1 poll-process) (%os-kill-process 2 kill-process) (%os-socket-connect 2 socket-connect)
        (%os-socket-listen 3 socket-listen) (%os-socket-accept 1 socket-accept)
        (%os-socket-local-port 1 socket-local-port) (%os-udp-socket 0 udp-socket) (%os-send-to 4 send-to)
        (%os-receive 2 receive) (%os-host-system 0 host-system) (%os-name-server 2 name-server) (%heap-in-use 0 heap-in-use) (%heap-size 1 heap-size)
        (%os-entropy 1 entropy) (%os-time-zone 1 time-zone) (%forward-object 2 forward-object)
        (%collect-garbage 0 collect)
        (%set-car 2 set-car) (%set-cdr 2 set-cdr)
        (%fixnum-quotient 2 (fixnum-truncate drop))
        (%fixnum-remainder 2 (fixnum-truncate swap drop))))

;;; The instructions that make values, not one value.
(setq *multiple-value-instructions* (quote (values-list apply-list)))

;;; Arithmetic on constant fixnums is folded at compile time.
(setq *foldable-primitives* '(%fixnum-add %fixnum-sub %fixnum-mul %fixnum-logand
                              %fixnum-logior %fixnum-logxor))

;;; Signals a PROGRAM-ERROR, of MESSAGE and OBJECTS, once the condition system
;;; is defined (09-conditions.lisp redefines this); until then a simple error.
(defun %program-error (message &rest objects)
  "Signals an error of MESSAGE and OBJECTS; 09-conditions.lisp redefines it to
signal a PROGRAM-ERROR."
  (apply #'error message objects))

(defun convert-primitive (form environment)
  "The node of a call of an inline primitive: a :PRIMITIVE node, or a :CONSTANT
node when the primitive is foldable and its arguments are constant fixnums."
  (let ((entry (assq (car form) *inline-primitives*))
        (arguments (convert-list (cdr form) environment)))
    (unless (= (length arguments) (cadr entry))
      (%program-error "Wrong number of arguments:" form))
    (if (and (memq (car form) *foldable-primitives*)
             (every (lambda (node) (and (eq (car (strip-the node)) :constant)
                                        (fixnump (cadr (strip-the node)))))
                    arguments))
        (list :constant (apply (symbol-function-of (car form))
                               (mapcar (lambda (node) (cadr (strip-the node))) arguments)))
        (list :primitive (caddr entry) arguments))))
(defun symbol-function-of (symbol)
  "The function of SYMBOL, read from its function cell."
  (%object-ref symbol 2))

(defun convert-special (form environment)
  "The node of FORM, whose operator %SPECIAL-FORM-P accepts."
  (case (car form)
    ((quote) (list :constant (cadr form)))
    ((function) (convert-function (cadr form) environment))
    ((lambda) (convert-lambda form environment nil))
    ((if) (list :if (convert (cadr form) environment) (convert (caddr form) environment)
                (convert (cadddr form) environment)))
    ((progn) (convert-body (cdr form) environment))
    ((setq) (convert-setq (cdr form) environment))
    ((let) (convert-let (cadr form) (cddr form) environment))
    ((let*) (convert-let* (cadr form) (cddr form) environment))
    ((locally) (convert-locally (cdr form) environment))
    ((block) (convert-block form environment))
    ((return-from) (convert-return-from form environment))
    ((tagbody) (convert-tagbody (cdr form) environment))
    ((go) (convert-go (cadr form) environment))
    ((catch) (list :catch (convert (cadr form) environment)
                   (convert-body (cddr form) environment)))
    ((throw) (list :throw (convert (cadr form) environment) (convert (caddr form) environment)))
    ((unwind-protect)
     (list :unwind-protect (convert (cadr form) (with-barrier environment))
           (convert-body (cddr form) (with-barrier environment))))
    ((flet) (convert-flet (cadr form) (cddr form) environment))
    ((labels) (convert-labels (cadr form) (cddr form) environment))
    ((macrolet) (convert-macrolet (cadr form) (cddr form) environment))
    ((symbol-macrolet) (convert-symbol-macrolet (cadr form) (cddr form) environment))
    ((multiple-value-call)
     (let ((inner (with-barrier environment)))
       ;; The function is a designator: a symbol names a global function
       ;; (CLHS, MULTIPLE-VALUE-CALL).
       (list :multiple-value-call
             (convert (if (and (consp (cadr form)) (eq (car (cadr form)) 'function))
                          (cadr form)
                          (let ((callee (gensym "FUNCTION")))
                            `(let ((,callee ,(cadr form)))
                               (if (functionp ,callee) ,callee (fdefinition ,callee)))))
                      inner)
             (convert-list (cddr form) inner))))
    ((multiple-value-prog1)
     (list :multiple-value-prog1 (convert (cadr form) environment)
           (convert-body (cddr form) (with-barrier environment))))
    ((progv)
     (let ((inner (with-barrier environment)))
       (list :progv (convert (cadr form) environment) (convert (caddr form) environment)
             (convert-body (cdddr form) inner))))
    ((the) (list :the (cadr form) (convert (caddr form) environment)))
    ((eval-when)
     (if (or (memq :execute (cadr form)) (memq 'eval (cadr form)))
         (convert-body (cddr form) environment)
         (list :constant nil)))
    ;; Evaluated now, or, while a file is compiled, through the hook, at load time.
    ((load-time-value)
     (list :constant (if *load-time-value-hook*
                          (funcall *load-time-value-hook* (cadr form))
                          (eval-compiled (cadr form)))))
    ((values) (list :values (convert-list (cdr form) environment)))
    (t (error "Unknown special operator:" (car form)))))

(defun assoc-equal (key alist)
  "The first pair of ALIST whose key is EQUAL to KEY, or NIL."
  (cond ((null alist) nil)
        ((and (car alist) (equal key (car (car alist)))) (car alist))
        (t (assoc-equal key (cdr alist)))))

(defun convert-function (name environment)
  "The node of FUNCTION of NAME: a symbol, a lambda expression or (SETF
symbol)."
  (cond ((symbolp name) (convert-function-name name environment))
        ((and (consp name) (eq (car name) 'lambda)) (convert-lambda name environment nil))
        ((and (consp name) (eq (car name) 'setf))
         ;; A local function of FLET or LABELS named (SETF NAME) first, then the
         ;; global setf function.
         (let ((entry (assoc-equal name (environment-functions environment))))
           (if entry
               (progn (note-reference (cdr entry) environment)
                      (list :variable (cdr entry)))
               (list :call (list :global-function '%setf-function)
                     (list (list :constant (cadr name)))))))
        (t (error "Not a function name:" name))))

(defun convert-setq (pairs environment)
  "The node of SETQ of PAIRS, alternating variables and forms."
  (cond ((null pairs) (list :constant nil))
        ((null (cddr pairs)) (convert-assignment (car pairs) (cadr pairs) environment))
        (t (list :progn (%convert-assignments pairs environment)))))
(defun %convert-assignments (pairs environment)
  "The nodes of the assignments of PAIRS, in order."
  (if (null pairs)
      nil
      (cons (convert-assignment (car pairs) (cadr pairs) environment)
            (%convert-assignments (cddr pairs) environment))))
(defun convert-assignment (symbol form environment)
  "The node of the assignment of FORM to the variable or symbol macro SYMBOL."
  (let ((entry (assq symbol (environment-variables environment)))
        (value (with-declared-types (convert form environment) symbol environment)))
    (cond ((and entry (consp (cdr entry)) (eq (cadr entry) :symbol-macro))
           (convert (list 'setf (caddr entry) form) environment))
          ((and (null entry) (get symbol '%symbol-macro))
           (convert (list 'setf (car (get symbol '%symbol-macro)) form) environment))
          ((or (null entry) (and (consp (cdr entry)) (eq (cadr entry) :special))
               (variable-special-p (cdr entry)))
           (list :set-special symbol value))
          (t (note-reference (cdr entry) environment)
             (record-set (cdr entry) 4 t)
             (list :set-variable (cdr entry) value)))))

(defun binding-variable (symbol environment specials)
  "A new variable record for a binding of SYMBOL in ENVIRONMENT, special when
SYMBOL is in SPECIALS or is proclaimed special."
  (make-variable symbol (environment-function environment)
                 (or (memq symbol specials) (special-declared-p symbol))))

;;; LET: the initial values are converted in the outer environment.
(defun convert-let (bindings body environment)
  "The node of LET. The declarations of BODY are recorded: bound ones on the
variables, free ones in the environment of BODY only (CLHS 3.3.4)."
  (let* ((specials (body-specials body))
         (specifiers (body-declarations body nil))
         (pairs (mapcar (lambda (binding)
                          (let ((name (if (consp binding) (car binding) binding))
                                (init (if (consp binding) (cadr binding) nil)))
                            (cons (binding-variable name environment specials)
                                  (convert init environment))))
                        bindings))
         (inner (extend-variables
                 environment
                 (append (mapcar (lambda (pair) (cons (variable-name (car pair)) (car pair)))
                                 pairs)
                         (mapcar (lambda (symbol) (list symbol :special)) specials))))
         (bound (mapcar (lambda (pair) (cons (variable-name (car pair)) (car pair))) pairs)))
    (declare-variables bound specifiers)
    (list :let pairs
          (convert-body (body-forms body nil)
                        (with-type-declarations (with-function-declarations inner specifiers)
                                                specifiers bound)))))

(defun convert-let* (bindings body environment)
  "Converts LET* as nested LETs. The declarations of BODY apply to the binding
of each variable, but free declarations apply to BODY only, not to the init
forms of later variables (CLHS 3.3.4)."
  (if (null bindings)
      (convert-locally body environment)
      (let ((name (if (consp (car bindings)) (car (car bindings)) (car bindings))))
        (convert-let (list (car bindings))
                     (if (cdr bindings)
                         (append (if (member name (body-specials body)) (list (list 'declare (list 'special name))) nil)
                                 (list (cons 'let* (cons (cdr bindings) body))))
                         body)
                     environment))))
(defun %declarations-of (body)
  "The DECLARE forms at the head of BODY."
  (if (and (consp (car body)) (eq (car (car body)) 'declare))
      (cons (car body) (%declarations-of (cdr body)))
      nil))

(defun convert-locally (body environment)
  "The node of LOCALLY, or of a body whose declarations are all free."
  (let ((specifiers (body-declarations body nil)))
    (convert-body (body-forms body nil)
                  (with-type-declarations
                   (with-function-declarations
                    (extend-variables environment
                                      (mapcar (lambda (symbol) (list symbol :special))
                                              (body-specials body)))
                    specifiers)
                   specifiers nil))))

;;; Lambda lists: returns (required optional rest keys allow-other-keys aux
;;; key-p) of the lambda list LIST, where optional is a list of (name default
;;; supplied), keys a list of (keyword name default supplied), aux a list of
;;; (name value).
(defun parse-lambda-list (list)
  "The parts of the lambda list LIST: (required optional rest keys
allow-other-keys aux key-p), where each optional is (name default supplied),
each key (keyword name default supplied) and each aux (name value)."
  (%parse-lambda-list list :required nil nil nil nil nil nil nil))
(defun %parse-lambda-list (list state required optional rest keys allow aux key-p)
  "Parses the rest of a lambda list, LIST, in STATE, the kind of parameter
being read, with the parts read so far."
  (cond ((null list)
         (list (reverse required) (reverse optional) rest (reverse keys) allow (reverse aux) key-p))
        ((eq (car list) '&optional)
         (%parse-lambda-list (cdr list) :optional required optional rest keys allow aux key-p))
        ((or (eq (car list) '&rest) (eq (car list) '&body))
         (%parse-lambda-list (cddr list) state required optional (cadr list) keys allow aux key-p))
        ((eq (car list) '&key)
         (%parse-lambda-list (cdr list) :key required optional rest keys allow aux t))
        ((eq (car list) '&allow-other-keys)
         (%parse-lambda-list (cdr list) state required optional rest keys t aux key-p))
        ((eq (car list) '&aux)
         (%parse-lambda-list (cdr list) :aux required optional rest keys allow aux key-p))
        (t
         (let ((item (car list)) (more (cdr list)))
           (case state
             ((:required)
              (%parse-lambda-list more state (cons item required) optional rest keys allow aux key-p))
             ((:optional)
              (%parse-lambda-list more state required
                                  (cons (if (consp item)
                                            (list (car item) (cadr item) (caddr item))
                                            (list item nil nil))
                                        optional)
                                  rest keys allow aux key-p))
             ((:key)
              (%parse-lambda-list more state required optional rest
                                  (cons (%parse-key item) keys) allow aux key-p))
             (t
              (%parse-lambda-list more state required optional rest keys allow
                                  (cons (if (consp item) (list (car item) (cadr item)) (list item nil))
                                        aux)
                                  key-p)))))))
(defun %parse-key (item)
  "The parsed form (keyword name default supplied) of the keyword parameter
specifier ITEM."
  (cond ((symbolp item) (list (%keyword-of item) item nil nil))
        ((consp (car item)) (list (car (car item)) (cadr (car item)) (cadr item) (caddr item)))
        (t (list (%keyword-of (car item)) (car item) (cadr item) (caddr item)))))
;;; The keyword named NAME. Until the packages of Core exist, keywords are the
;;; symbols of the seed whose names begin with a colon; Core redefines this.
(defun %make-keyword (name)
  "The keyword named NAME: until the packages of Core exist, the symbol of the
seed whose name is NAME preceded by a colon. Core redefines it."
  (intern (%colon-name name)))
(defun %keyword-of (symbol)
  "The keyword whose name is that of SYMBOL."
  (%make-keyword (%object-ref symbol 0)))
(defun %colon-name (name)
  "A new string of NAME preceded by a colon."
  (let* ((length (%object-ref name 0))
         (string (%allocate-object 47 1 (+ 1 (ash (+ (* (+ length 1) 4) 7) -3)))))
    (%object-set string 0 (+ length 1))
    (%raw-set32 string 0 58)
    (%copy-characters name string 0 1 length)
    string))
(defun %copy-characters (from to from-index to-index count)
  "Copies COUNT characters of the string FROM, from FROM-INDEX, into the string
TO, from TO-INDEX."
  (unless (= count 0)
    (%raw-set32 to to-index (%raw-ref32 from from-index))
    (%copy-characters from to (+ from-index 1) (+ to-index 1) (- count 1))))

;;; A lambda becomes a :FUNCTION node over a function record whose parameters
;;; are (kind variable default supplied keyword) for each parameter, in order.
(defun convert-lambda (form environment name)
  "The :FUNCTION node of the lambda expression FORM. The declarations of its
body about functions and compilation apply to the whole of it, the default
forms of the parameters included; its other free declarations to the body."
  (let* ((function (make-function-record (environment-function environment) name))
         (parsed (parse-lambda-list (cadr form)))
         (body (cddr form))
         ;; The declarations may follow a documentation string (CLHS 3.4.11).
         (specifiers (body-declarations body t))
         (specials (%declaration-specials specifiers))
         (inner (with-function-declarations
                 (make-environment (environment-variables environment)
                                  (environment-functions environment)
                                  (environment-blocks environment)
                                  (environment-tags environment)
                                  function nil (environment-declarations environment))
                 specifiers))
         (parameters nil))
    (dolist (symbol (first parsed))
      (let ((variable (binding-variable symbol inner specials)))
        (setq parameters (append parameters (list (list :required variable))))
        (setq inner (extend-variables inner (list (cons symbol variable))))))
    (dolist (item (second parsed))
      (let ((default (convert (second item) inner))
            (variable (binding-variable (first item) inner specials)))
        (setq inner (extend-variables inner (list (cons (first item) variable))))
        (let ((supplied (and (third item) (binding-variable (third item) inner specials))))
          (when supplied (setq inner (extend-variables inner (list (cons (third item) supplied)))))
          (setq parameters (append parameters (list (list :optional variable default supplied)))))))
    (when (third parsed)
      (let ((variable (binding-variable (third parsed) inner specials)))
        (setq parameters (append parameters (list (list :rest variable))))
        (setq inner (extend-variables inner (list (cons (third parsed) variable))))))
    (when (seventh-of parsed)
      (let ((keys-variable (make-variable (gensym) function nil)))
        (setq parameters (append parameters (list (list :keys keys-variable (fifth-of parsed)
                                                        (mapcar #'car (fourth parsed))))))
        (dolist (item (fourth parsed))
          (let ((default (convert (third item) inner))
                (variable (binding-variable (second item) inner specials)))
            (setq inner (extend-variables inner (list (cons (second item) variable))))
            (let ((supplied (and (fourth item) (binding-variable (fourth item) inner specials))))
              (when supplied
                (setq inner (extend-variables inner (list (cons (fourth item) supplied)))))
              (setq parameters (append parameters
                                       (list (list :key variable default supplied (first item)
                                                   keys-variable)))))))))
    (dolist (item (sixth-of parsed))
      (let ((value (convert (second item) inner))
            (variable (binding-variable (first item) inner specials)))
        (setq inner (extend-variables inner (list (cons (first item) variable))))
        (setq parameters (append parameters (list (list :aux variable value))))))
    (setq inner (extend-variables inner (mapcar (lambda (symbol) (list symbol :special)) specials)))
    (let ((bound (lambda-bound-variables parameters)))
      (declare-variables bound specifiers)
      (setq inner (with-type-declarations inner specifiers bound)))
    (record-set function 11 (environment-declarations inner))
    (record-set function 1 parameters)
    (record-set function 10 (list (length (first parsed))
                                  (if (or (third parsed) (seventh-of parsed))
                                      255
                                      (+ (length (first parsed)) (length (second parsed))))))
    (record-set function 2 (convert-body (body-forms body t) inner))
    (list :function function)))
(defun lambda-bound-variables (parameters)
  "An alist from the names of the variables that the PARAMETERS of a lambda
list bind, supplied-p variables included, to their records."
  (let ((bound nil))
    (dolist (parameter parameters)
      (let ((variables (case (car parameter)
                         ((:required :rest :aux) (list (cadr parameter)))
                         ((:optional :key) (if (cadddr parameter)
                                               (list (cadr parameter) (cadddr parameter))
                                               (list (cadr parameter))))
                         (t nil))))
        (dolist (variable variables)
          (setq bound (cons (cons (variable-name variable) variable) bound)))))
    bound))
(defun fourth-of (list)
  "The fourth element of LIST."
  (nth 3 list))
(defun fifth-of (list)
  "The fifth element of LIST."
  (nth 4 list))
(defun sixth-of (list)
  "The sixth element of LIST."
  (nth 5 list))
(defun seventh-of (list)
  "The seventh element of LIST."
  (nth 6 list))

(defun local-function-lambda (definition)
  "The lambda expression of the local function DEFINITION of FLET or LABELS,
its forms within an implicit block of the function's name (CLHS, FLET)."
  (let* ((name (car definition))
         (body (cddr definition))
         (forms (body-forms body t)))
    (list* 'lambda (cadr definition)
           (append (%body-head body forms)
                   (list (list* 'block (if (consp name) (cadr name) name) forms))))))
(defun %body-head (body forms)
  "The declarations and documentation of BODY that come before its FORMS."
  (if (eq body forms) nil (cons (car body) (%body-head (cdr body) forms))))

(defun function-bound-variables (variables)
  "An alist from (FUNCTION name), as a declaration names a local function, to
the VARIABLES that hold the local functions."
  (mapcar (lambda (variable) (cons (list 'function (variable-name variable)) variable)) variables))

(defun convert-flet (definitions body environment)
  "The node of FLET. Declarations of BODY that name its functions are bound
to them."
  (let* ((pairs (mapcar (lambda (definition)
                          (cons (make-variable (car definition) (environment-function environment) nil)
                                (convert-lambda (local-function-lambda definition) environment
                                                (car definition))))
                        definitions))
         (inner (extend-functions environment
                                  (mapcar (lambda (pair) (cons (variable-name (car pair)) (car pair)))
                                          pairs))))
    (declare-variables (function-bound-variables (mapcar #'car pairs)) (body-declarations body nil))
    (list :let pairs (convert-locally body inner))))

(defun convert-labels (definitions body environment)
  "The node of LABELS. Declarations of BODY that name its functions are bound
to them."
  (let* ((variables (mapcar (lambda (definition)
                              (make-variable (car definition) (environment-function environment) nil))
                            definitions))
         (inner (extend-functions environment
                                  (mapcar (lambda (variable) (cons (variable-name variable) variable))
                                          variables)))
         (functions (mapcar (lambda (definition)
                              (convert-lambda (local-function-lambda definition) inner (car definition)))
                            definitions)))
    ;; The functions refer to each other through boxes.
    (dolist (variable variables) (record-set variable 4 t) (record-set variable 3 t))
    (declare-variables (function-bound-variables variables) (body-declarations body nil))
    (list :labels (%pair-lists variables functions) (convert-locally body inner))))
(defun %pair-lists (a b)
  "A list of the conses of the corresponding elements of the lists A and B."
  (if (null a) nil (cons (cons (car a) (car b)) (%pair-lists (cdr a) (cdr b)))))

(defun convert-macrolet (definitions body environment)
  "The node of MACROLET: BODY with the local macros of DEFINITIONS in its
environment."
  (convert-locally body
                   (extend-functions
                    environment
                    (mapcar (lambda (definition)
                              (list (car definition) :macro
                                    ;; The expander is defined in the macros and symbol macros
                                    ;; of ENVIRONMENT (CLHS, MACROLET).
                                    (%eval-in-macro-environment
                                     ;; Once DEFMACRO exists, a local macro takes a full macro
                                     ;; lambda list, &whole and &environment included (CLHS 3.4.4).
                                     ;; FBOUNDP is not yet defined when the compiler is.
                                     (if (functionp (%object-ref (quote %macro-expander) 2))
                                         (%macro-expander (car definition) (cadr definition) (cddr definition))
                                         `(lambda (%form %environment)
                                            (apply (lambda ,(%rest-lambda-list (cadr definition))
                                                     ,@(cddr definition))
                                                   (cdr %form))))
                                     environment)))
                            definitions))))

(defun %innermost-entries (entries kind)
  "Of ENTRIES, innermost first, the innermost entry of each name, when it is
of KIND (:MACRO or :SYMBOL-MACRO)."
  (let ((seen nil) (kept nil))
    (dolist (entry entries (nreverse kept))
      (unless (member (car entry) seen)
        (push (car entry) seen)
        (when (and (consp (cdr entry)) (eq (cadr entry) kind))
          (push entry kept))))))

(defun %macro-environment (environment)
  "The environment of only the local macros and symbol macros of ENVIRONMENT
that are not shadowed in it, in which the expander of a MACROLET is defined:
the consequences of its referring to a local variable or function are
undefined (CLHS, MACROLET)."
  (make-environment (%innermost-entries (environment-variables environment) :symbol-macro)
                    (%innermost-entries (environment-functions environment) :macro)
                    nil nil nil nil nil))

(defun %eval-in-macro-environment (form environment)
  "Compiles and runs FORM, as a function of no arguments, in the local macros
and symbol macros of ENVIRONMENT, and returns its values."
  (funcall (%make-function
            (%compile-record
             (cadr (convert-lambda (list 'lambda nil form) (%macro-environment environment) nil))))))

(defun convert-symbol-macrolet (definitions body environment)
  "The node of SYMBOL-MACROLET: BODY with the symbol macros of DEFINITIONS in
its environment. A program error when a name is not a symbol that may name a
symbol macro."
  ;; A symbol macro may not name a constant or a special variable, nor be
  ;; declared special in BODY (CLHS, SYMBOL-MACROLET).
  (dolist (definition definitions)
    (let ((name (car definition)))
      (when (or (not (symbolp name)) (null name) (eq name t) (%keywordp name) (get name 'constant)
                (special-declared-p name) (member name (body-specials body)))
        (%program-error "SYMBOL-MACROLET cannot define a symbol macro named" name))))
  (convert-locally body
                   (extend-variables environment
                                     (mapcar (lambda (definition)
                                               (list (car definition) :symbol-macro (cadr definition)))
                                             definitions))))

(defun convert-block (form environment)
  "The node of BLOCK: a :BLOCK node, or the node of its body when no
RETURN-FROM names it."
  (let* ((block (make-block (cadr form) (environment-function environment)
                            (environment-barriers environment)))
         (inner (extend-blocks environment (list (cons (cadr form) block)))))
    (let ((body (convert-body (cddr form) inner)))
      ;; A block that no RETURN-FROM names is its body.
      (if (record-ref block 9) (list :block block body) body))))

;;; A RETURN-FROM is non-local when it is in another function than its block,
;;; or crosses a barrier: UNWIND-PROTECT, PROGV or MULTIPLE-VALUE-CALL.
(defun convert-return-from (form environment)
  "The node of RETURN-FROM. The exit is non-local when it is in another
function than its block, or crosses a barrier: UNWIND-PROTECT, PROGV or
MULTIPLE-VALUE-CALL."
  (let ((entry (assq (cadr form) (environment-blocks environment))))
    (unless entry (error "No block named" (cadr form)))
    (let ((block (cdr entry)))
      (record-set block 9 t)
      (when (or (not (eq (record-ref block 1) (environment-function environment)))
                (not (eq (record-ref block 4) (environment-barriers environment))))
        (make-non-local block 3 2 environment))
      (list :return-from block (convert (caddr form) environment)))))
(defun make-non-local (record tag-index flag-index environment)
  "Marks RECORD, a block or tagbody record, non-local, by setting the field
FLAG-INDEX, gives it a new variable for its catch tag in the field TAG-INDEX,
and records a reference to that variable from ENVIRONMENT."
  (unless (record-ref record flag-index)
    (record-set record flag-index t)
    (record-set record tag-index
                (make-variable (gensym) (if (= flag-index 2) (record-ref record 1) (record-ref record 0))
                               nil)))
  (note-reference (record-ref record tag-index) environment))

(defun convert-tagbody (items environment)
  "The node of TAGBODY of ITEMS: a :TAGBODY node whose tags are replaced by
their indices."
  (let* ((tagbody (make-tagbody (environment-function environment)
                                (environment-barriers environment)))
         (tags (remove-if-not (lambda (item) (atom item)) items))
         (inner (extend-tags environment
                             (mapcar (lambda (tag) (list tag tagbody (position tag tags))) tags))))
    (list :tagbody tagbody
          (mapcar (lambda (item)
                    (if (atom item)
                        (list :tag (position item tags))
                        (convert item inner)))
                  items))))

(defun convert-go (tag environment)
  "The node of GO to TAG, which is non-local when it is in another function
than its TAGBODY, or crosses a barrier."
  (let ((entry (assoc tag (environment-tags environment))))
    (unless entry (error "No tag" tag))
    (let ((tagbody (cadr entry)))
      (when (or (not (eq (record-ref tagbody 0) (environment-function environment)))
                (not (eq (record-ref tagbody 3) (environment-barriers environment))))
        (make-non-local tagbody 2 1 environment))
      (list :go tagbody (caddr entry)))))

;;; Generation

(setq *label-counter* 0)
;;; When not NIL, a function of the form of a LOAD-TIME-VALUE, which returns the
;;; constant that stands for its value: set while a file is compiled.
(setq *load-time-value-hook* nil)
(defun new-label ()
  "A new label, (:LABEL number)."
  (setq *label-counter* (+ *label-counter* 1)) (list :label *label-counter*))

;;; Emits INSTRUCTION in FUNCTION, whose effect on the depth of the stack is
;;; DELTA.
(defun emit (function instruction delta)
  "Emits INSTRUCTION in FUNCTION, whose effect on the depth of the stack is
DELTA."
  (record-set function 5 (cons instruction (record-ref function 5)))
  (record-set function 8 (+ (record-ref function 8) delta)))
(defun emit-label (function label)
  "Places LABEL at the current position of the instructions of FUNCTION."
  (record-set function 5 (cons (list :define (cadr label)) (record-ref function 5))))
(defun depth (function)
  "The depth of the stack of FUNCTION at the current instruction."
  (record-ref function 8))
(defun set-depth (function depth)
  "Sets the depth of the stack of FUNCTION at the current instruction to DEPTH."
  (record-set function 8 depth))
(defun dynamic-entries (function)
  "The dynamic entries that FUNCTION has open at the current instruction,
innermost first: :BIND, :CATCH, :UNWIND-PROTECT or :PROGV."
  (record-ref function 9))
(defun push-dynamic (function entry)
  "Records ENTRY as the innermost dynamic entry open in FUNCTION."
  (record-set function 9 (cons entry (dynamic-entries function))))
(defun pop-dynamic (function)
  "Removes the innermost dynamic entry open in FUNCTION."
  (record-set function 9 (cdr (dynamic-entries function))))

(defun constant-index (function object)
  "The index of OBJECT among the constants of FUNCTION, which is added when it
is not already one, by EQ."
  (let ((index (%position-eq object (record-ref function 6) 0)))
    (or index
        (progn (record-set function 6 (append (record-ref function 6) (list object)))
               (- (length (record-ref function 6)) 1)))))
(defun %position-eq (object list index)
  "The position of OBJECT in LIST, by EQ, counted from INDEX, or NIL."
  (cond ((null list) nil)
        ((eq object (car list)) index)
        (t (%position-eq object (cdr list) (+ index 1)))))

(defun allocate-local (function)
  "The index of a new local of FUNCTION."
  (record-set function 7 (+ (record-ref function 7) 1))
  (- (record-ref function 7) 1))

(defun emit-constant (function object)
  "Emits in FUNCTION the instruction that pushes OBJECT."
  (cond ((null object) (emit function '(push-nil) 1))
        ((eq object t) (emit function '(push-t) 1))
        ((and (fixnump object) (<= -1073741824 object) (< object 1073741824))
         (emit function (list 'push-fixnum object) 1))
        (t (emit function (list 'push-constant (constant-index function object)) 1))))

;;; Ends a single-valued node in CONTEXT, its value on the stack.
(defun finish-single (function context)
  "Ends a single-valued node in CONTEXT, its value on the stack."
  (case context
    ((:effect) (emit function '(drop) -1))
    ((:multiple) (emit function '(single-value) 0))
    ((:tail) (emit function '(return-single) -1))
    (t nil)))
;;; Ends a node in CONTEXT whose primary value is on the stack and whose count
;;; of values is set.
(defun finish-multiple (function context)
  "Ends a node in CONTEXT whose primary value is on the stack and whose count
of values is set."
  (case context
    ((:effect) (emit function '(drop) -1))
    ((:tail) (emit function '(return) -1))
    (t nil)))

(defun tail-allowed-p (function)
  "True when a call in tail position in FUNCTION may be a tail call: no dynamic
entry is open."
  (null (dynamic-entries function)))

(defun generate (node function context)
  "Emits in FUNCTION the instructions of NODE in CONTEXT: :EFFECT, :VALUE,
:MULTIPLE or :TAIL."
  (case (car node)
    ((:constant) (emit-constant function (cadr node)) (finish-single function context))
    ((:variable) (generate-variable (cadr node) function) (finish-single function context))
    ((:special) (emit-constant function (cadr node)) (emit function '(symbol-value) 0)
                (finish-single function context))
    ((:set-variable) (generate-set-variable (cadr node) (caddr node) function)
                     (finish-single function context))
    ((:set-special) (emit-constant function (cadr node)) (generate (caddr node) function :value)
                    (emit function '(set-symbol-value) -1) (finish-single function context))
    ((:global-function) (emit-constant function (cadr node))
                        (emit function '(symbol-function) 0) (finish-single function context))
    ((:if) (generate-if node function context))
    ((:progn) (generate-progn (cadr node) function context))
    ((:let) (generate-let (cadr node) (caddr node) function context))
    ((:labels) (generate-labels (cadr node) (caddr node) function context))
    ((:function) (generate-closure (cadr node) function) (finish-single function context))
    ((:call) (generate-call (cadr node) (caddr node) function context))
    ((:the) (generate (caddr node) function context))
    ((:primitive) (dolist (argument (caddr node)) (generate argument function :value))
                  (generate-primitive-instructions (cadr node) (length (caddr node)) function)
                  (if (memq (cadr node) *multiple-value-instructions*)
                      (finish-multiple function context)
                      (finish-single function context)))
    ((:values) (generate-values (cadr node) function context))
    ((:block) (generate-block (cadr node) (caddr node) function context))
    ((:return-from) (let ((start (depth function)))
                      (generate-return-from (cadr node) (caddr node) function)
                      (end-transfer function start context)))
    ((:tagbody) (generate-tagbody (cadr node) (caddr node) function context))
    ((:go) (let ((start (depth function)))
             (generate-go (cadr node) (caddr node) function)
             (end-transfer function start context)))
    ((:catch) (generate-catch (cadr node) (caddr node) function context))
    ((:throw) (let ((start (depth function)))
                (generate (cadr node) function :value)
                (generate (caddr node) function :multiple)
                (emit function (quote (throw)) -2)
                (end-transfer function start context)))
    ((:unwind-protect) (generate-unwind-protect (cadr node) (caddr node) function context))
    ((:multiple-value-call) (generate-multiple-value-call (cadr node) (caddr node) function context))
    ((:multiple-value-prog1) (generate-multiple-value-prog1 (cadr node) (caddr node) function context))
    ((:progv) (generate-progv node function context))
    (t (error "Unknown node:" (car node)))))

;;; Pushes the value of VARIABLE, or its box when BOX is true.
(defun generate-variable-reference (variable function box)
  "Pushes the value of VARIABLE, or its box when BOX is true."
  (if (eq (variable-function variable) function)
      (emit function (list 'local-ref (variable-local variable)) 1)
      (emit function (list 'closure-ref (%position-eq variable (function-free function) 0)) 1))
  (when (and (variable-boxed-p variable) (not box))
    (emit function '(car) 0)))
(defun generate-variable (variable function)
  "Pushes the value of VARIABLE."
  (generate-variable-reference variable function nil))

(defun generate-set-variable (variable value function)
  "Stores the value of the node VALUE in the lexical VARIABLE and leaves the
value on the stack."
  (if (variable-boxed-p variable)
      (progn (generate-variable-reference variable function t)
             (generate value function :value)
             (emit function '(set-car) -1))
      (progn (generate value function :value)
             (emit function '(dup) 1)
             (emit function (list 'local-set (variable-local variable)) -1))))

;;; Binds VARIABLE to the value on the stack: a local (boxed if needed), or a
;;; special binding, whose symbol must then be below the value.
(defun bind-variable (variable function)
  "Binds VARIABLE to the value on the stack: a local, boxed when needed, or a
special binding, whose symbol must then be below the value."
  (if (variable-special-p variable)
      (progn (emit function '(bind) -2) (push-dynamic function :bind))
      (progn (record-set variable 5 (allocate-local function))
             (when (variable-boxed-p variable)
               (emit function '(push-nil) 1)
               (emit function '(cons) -1))
             (emit function (list 'local-set (variable-local variable)) -1))))
(defun prepare-binding (variable function)
  "Pushes the symbol of VARIABLE when it is special, before its value, for
BIND-VARIABLE."
  (when (variable-special-p variable) (emit-constant function (variable-name variable))))

(defun generate-if (node function context)
  "Emits the :IF NODE in CONTEXT."
  (let ((else (new-label)) (end (new-label)) (start (depth function)))
    (generate (cadr node) function :value)
    (emit function (list 'jump-if-nil else) -1)
    (generate (caddr node) function context)
    (unless (eq context :tail) (emit function (list 'jump end) 0))
    (set-depth function start)
    (emit-label function else)
    (generate (cadddr node) function context)
    (emit-label function end)))

(defun generate-progn (nodes function context)
  "Emits NODES in order, the last in CONTEXT and the others for effect."
  (if (null (cdr nodes))
      (generate (car nodes) function context)
      (progn (generate (car nodes) function :effect)
             (generate-progn (cdr nodes) function context))))

;;; The context of a body run inside a dynamic entry: a tail position becomes
;;; :MULTIPLE, and the return follows the end of the entry.
(defun inner-context (context)
  "The context of a body run inside a dynamic entry: a tail position becomes
:MULTIPLE, and the return follows the end of the entry."
  (if (eq context :tail) :multiple context))
(defun finish-inner (function context)
  "Emits the return that follows a dynamic entry when CONTEXT is :TAIL."
  (when (eq context :tail) (emit function '(return) -1)))

(defun count-specials (pairs)
  "The number of the variables of PAIRS, (variable . node), that are special."
  (length (remove-if-not (lambda (pair) (variable-special-p (car pair))) pairs)))

(defun generate-let (pairs body function context)
  "Emits the :LET of PAIRS, (variable . node), and BODY in CONTEXT: the values
are computed in order, then bound; special bindings are undone after BODY."
  (let ((specials (count-specials pairs)))
    (dolist (pair pairs)
      (prepare-binding (car pair) function)
      (generate (cdr pair) function :value))
    (dolist (pair (reverse pairs)) (bind-variable (car pair) function))
    (if (= specials 0)
        (generate body function context)
        (progn (generate body function (inner-context context))
               (emit function (list 'unbind specials) 0)
               (dotimes-pop function specials)
               (finish-inner function context)))))
(defun dotimes-pop (function count)
  "Removes the COUNT innermost dynamic entries of FUNCTION."
  (unless (= count 0) (pop-dynamic function) (dotimes-pop function (- count 1))))

(defun generate-labels (pairs body function context)
  "Emits the :LABELS of PAIRS, (variable . node), and BODY in CONTEXT: each
variable holds a box, so that the functions can refer to each other."
  (dolist (pair pairs)
    (record-set (car pair) 5 (allocate-local function))
    (emit function '(push-nil) 1)
    (emit function '(push-nil) 1)
    (emit function '(cons) -1)
    (emit function (list 'local-set (variable-local (car pair))) -1))
  (dolist (pair pairs)
    (emit function (list 'local-ref (variable-local (car pair))) 1)
    (generate (cdr pair) function :value)
    (emit function '(set-car) -1)
    (emit function '(drop) -1))
  (generate body function context))

;;; A closure of FUNCTION-NODE's function: its code object, then the values or
;;; boxes of its free variables.
(defun generate-closure (inner function)
  "Pushes a closure of the function record INNER: its code object, then the
values or boxes of its free variables."
  (let ((code (compile-function-record inner)))
    (emit-constant function code)
    (dolist (variable (function-free inner))
      (generate-variable-reference variable function t))
    (emit function (list 'make-closure (length (function-free inner)))
          (- 0 (length (function-free inner))))))

(defun generate-call (callee arguments function context)
  "Emits the call of the node CALLEE on the nodes ARGUMENTS in CONTEXT, as a
tail call when that is allowed."
  (generate callee function :value)
  (dolist (argument arguments) (generate argument function :value))
  (let ((count (length arguments)))
    (if (and (eq context :tail) (tail-allowed-p function))
        (emit function (list 'tail-call count) (- 0 (+ count 1)))
        (progn (emit function (list 'call count) (- 0 count))
               (finish-multiple function context)))))

(defun generate-values (arguments function context)
  "Emits VALUES of the nodes ARGUMENTS in CONTEXT."
  (if (eq context :effect)
      (dolist (argument arguments) (generate argument function :effect))
      (progn (dolist (argument arguments) (generate argument function :value))
             (emit function (list 'values (length arguments)) (- 1 (length arguments)))
             (finish-multiple function context))))

(defun generate-block (block body function context)
  "Emits the :BLOCK of the block record BLOCK and BODY in CONTEXT: a non-local
block is a catch whose tag is a new cons."
  (let ((end (new-label)) (inner (inner-context context)))
    (record-set block 5 end)
    (record-set block 6 inner)
    (if (record-ref block 2)
        ;; Non-local: a catch whose tag is a new cons.
        (let ((handler (new-label)))
          (emit function '(push-nil) 1)
          (emit function '(push-nil) 1)
          (emit function '(cons) -1)
          (bind-variable (record-ref block 3) function)
          (generate-variable (record-ref block 3) function)
          (emit function (list 'catch-open handler) -1)
          (push-dynamic function :catch)
          (record-set block 7 (depth function))
          (record-set block 8 (dynamic-entries function))
          (generate body function :multiple)
          (emit function '(frame-close) 0)
          (pop-dynamic function)
          (emit-label function handler)
          (finish-multiple function inner))
        (progn
          (record-set block 7 (depth function))
          (record-set block 8 (dynamic-entries function))
          (generate body function inner)))
    (emit-label function end)
    (finish-inner function context)))

(defun generate-return-from (block value function)
  "Emits the exit from BLOCK with the values of the node VALUE: a throw for a
non-local block, otherwise an unwinding of the dynamic entries and a jump to
its end."
  (if (record-ref block 2)
      (progn (generate-variable (record-ref block 3) function)
             (generate value function :multiple)
             (emit function '(throw) -2))
      (let ((context (record-ref block 6)))
        (generate value function (if (eq context :effect) :effect :multiple))
        (generate-unwind-to (record-ref block 8) function)
        (let ((excess (- (- (depth function) (record-ref block 7))
                         (if (eq context :effect) 0 1))))
          (if (eq context :effect)
              (emit-drops function excess)
              (unless (= excess 0)
                (emit function (list 'drop-under excess) (- 0 excess)))))
        (emit function (list (quote jump) (record-ref block 5)) 0))))

(defun emit-drops (function count)
  "Emits COUNT drops in FUNCTION."
  (unless (= count 0) (emit function '(drop) -1) (emit-drops function (- count 1))))

;;; Undoes the dynamic entries of FUNCTION down to ENTRIES, for a local exit.
(defun generate-unwind-to (entries function)
  "Undoes the dynamic entries of FUNCTION down to ENTRIES, for a local exit."
  (%generate-unwind (dynamic-entries function) entries function))
(defun %generate-unwind (current target function)
  "Undoes the dynamic entries from CURRENT down to TARGET, for a local exit: an
error for an entry that a local exit cannot cross."
  (unless (eq current target)
    (case (car current)
      ((:bind) (emit function '(unbind 1) 0))
      ((:catch) (emit function '(frame-close) 0))
      (t (error "Cannot exit locally through" (car current))))
    (%generate-unwind (cdr current) target function)))

(defun generate-tagbody (tagbody items function context)
  "Emits the :TAGBODY of the tagbody record TAGBODY and ITEMS in CONTEXT; its
value is NIL."
  (let ((labels (mapcar (lambda (item) (new-label))
                        (remove-if-not (lambda (item) (eq (car item) :tag)) items))))
    (record-set tagbody 4 labels)
    (if (record-ref tagbody 1)
        (generate-non-local-tagbody tagbody items labels function)
        (progn
          (record-set tagbody 5 (depth function))
          (record-set tagbody 6 (dynamic-entries function))
          (dolist (item items)
            (if (eq (car item) :tag)
                (emit-label function (nth (cadr item) labels))
                (generate item function :effect)))))
    (emit-constant function nil)
    (finish-single function context)))

(defun generate-non-local-tagbody (tagbody items labels function)
  "Emits a TAGBODY that GO reaches non-locally: a catch whose tag is a new
cons, and whose handler receives the index of a tag, establishes the catch
again and continues at that tag."
  (let ((handler (new-label)) (end (new-label)) (start (depth function)))
    (record-set tagbody 7 handler)
    (emit function (quote (push-nil)) 1)
    (emit function '(push-nil) 1)
    (emit function '(cons) -1)
    (bind-variable (record-ref tagbody 2) function)
    (let ((base (depth function)))
      (generate-variable (record-ref tagbody 2) function)
      (emit function (list 'catch-open handler) -1)
      (push-dynamic function :catch)
      (record-set tagbody 5 (depth function))
      (record-set tagbody 6 (dynamic-entries function))
      (dolist (item items)
        (if (eq (car item) :tag)
            (emit-label function (nth (cadr item) labels))
            (generate item function :effect)))
      (emit function '(frame-close) 0)
      (pop-dynamic function)
      (emit function (list 'jump end) 0)
      ;; The handler receives the index of the tag; it re-establishes the
      ;; catch and continues at the tag.
      (emit-label function handler)
      (set-depth function (+ base 1))
      (%generate-dispatch labels 0 tagbody function base)
      (emit-label function end)
      (set-depth function base))))
(defun %generate-dispatch (labels index tagbody function base)
  "Emits the dispatch of a non-local TAGBODY on the index on the stack, from
INDEX, to LABELS; BASE is the depth below the index."
  (when labels
    (let ((next (new-label)))
      (emit function '(dup) 1)
      (emit function (list 'push-fixnum index) 1)
      (emit function '(fixnum-eq) -1)
      (emit function (list 'jump-if-nil next) -1)
      (emit function '(drop) -1)
      (generate-variable (record-ref tagbody 2) function)
      (emit function (list 'catch-open (record-ref tagbody 7)) -1)
      (emit function (list 'jump (car labels)) 0)
      (emit-label function next)
      (set-depth function (+ base 1))
      (%generate-dispatch (cdr labels) (+ index 1) tagbody function base))))

(defun generate-go (tagbody index function)
  "Emits GO to the tag of INDEX in TAGBODY: a throw of the index when the
tagbody is non-local, otherwise an unwinding and a jump."
  (if (record-ref tagbody 1)
      (progn (generate-variable (record-ref tagbody 2) function)
             (emit function (list 'push-fixnum index) 1)
             (emit function '(throw) -2))
      (progn (generate-unwind-to (record-ref tagbody 6) function)
             (emit-drops function (- (depth function) (record-ref tagbody 5)))
             (emit function (list 'jump (nth index (record-ref tagbody 4))) 0)))
  nil)

(defun generate-catch (tag body function context)
  "Emits the CATCH of the nodes TAG and BODY in CONTEXT."
  (let ((handler (new-label)) (inner (inner-context context)))
    (generate tag function :value)
    (emit function (list 'catch-open handler) -1)
    (push-dynamic function :catch)
    (generate body function :multiple)
    (emit function '(frame-close) 0)
    (pop-dynamic function)
    (emit-label function handler)
    (finish-multiple function inner)
    (finish-inner function context)))

(defun generate-unwind-protect (protected cleanup function context)
  "Emits the UNWIND-PROTECT of the nodes PROTECTED and CLEANUP in CONTEXT: the
values of PROTECTED are saved while CLEANUP runs."
  (let ((cleanup-label (new-label)) (inner (inner-context context)))
    (emit function (list 'unwind-protect-open cleanup-label) 0)
    (push-dynamic function :unwind-protect)
    (if (eq inner :effect)
        (generate protected function :effect)
        (progn (generate protected function :multiple)
               (emit function '(push-values) 0)))
    ;; The cleanup starts with the record that CONTINUE-UNWIND pops.
    (emit function '(unwind-protect-close) 1)
    (pop-dynamic function)
    (emit-label function cleanup-label)
    (generate cleanup function :effect)
    (emit function '(continue-unwind) -1)
    (unless (eq inner :effect)
      (emit function '(pop-values) 0)
      (finish-multiple function inner))
    (finish-inner function context)))

(defun generate-multiple-value-call (callee arguments function context)
  "Emits MULTIPLE-VALUE-CALL of the node CALLEE on all the values of the nodes
ARGUMENTS in CONTEXT; a local counts the values."
  (let ((count (allocate-local function)))
    (generate callee function :value)
    (emit function '(push-fixnum 0) 1)
    (emit function (list 'local-set count) -1)
    (dolist (argument arguments)
      (generate argument function :multiple)
      (emit function '(push-values) 0)
      (emit function (list 'local-ref count) 1)
      (emit function '(fixnum-add) -1)
      (emit function (list 'local-set count) -1))
    (emit function (list 'local-ref count) 1)
    (emit function '(call-dynamic) -1)
    (finish-multiple function context)))

(defun generate-multiple-value-prog1 (first rest function context)
  "Emits MULTIPLE-VALUE-PROG1 of the nodes FIRST and REST in CONTEXT: the
values of FIRST are saved while REST runs."
  (if (eq context :effect)
      (progn (generate first function :effect) (generate rest function :effect))
      (progn (generate first function :multiple)
             (emit function '(push-values) 0)
             (generate rest function :effect)
             (emit function '(pop-values) 0)
             (finish-multiple function context))))

(defun generate-progv (node function context)
  "Emits the :PROGV NODE in CONTEXT, through %PROGV-BIND and %UNBIND."
  (let ((count (allocate-local function)) (inner (inner-context context)))
    (generate (list :global-function '%progv-bind) function :value)
    (generate (cadr node) function :value)
    (generate (caddr node) function :value)
    (emit function '(call 2) -2)
    (emit function (list 'local-set count) -1)
    (push-dynamic function :progv)
    (generate (cadddr node) function (if (eq inner :effect) :effect :multiple))
    (unless (eq inner :effect) (emit function '(push-values) 0))
    (generate (list :global-function '%unbind) function :value)
    (emit function (list 'local-ref count) 1)
    (emit function '(call 1) -1)
    (emit function '(drop) -1)
    (pop-dynamic function)
    (unless (eq inner :effect)
      (emit function '(pop-values) 0)
      (finish-multiple function inner))
    (finish-inner function context)))

;;; Parameters

(defun generate-parameters (function)
  "Emits the binding of the parameters of FUNCTION to its arguments, in order."
  (let ((index 0))
    (dolist (parameter (record-ref function 1))
      (let ((kind (car parameter)) (variable (cadr parameter)))
        (case kind
          ((:required)
           (prepare-binding variable function)
           (emit function (list 'argument-ref index) 1)
           (bind-variable variable function)
           (setq index (+ index 1)))
          ((:optional)
           (generate-optional variable (caddr parameter) (cadddr parameter) index function)
           (setq index (+ index 1)))
          ((:rest)
           (prepare-binding variable function)
           (emit function (list 'rest-list index) 1)
           (bind-variable variable function))
          ((:keys)
           (emit function (list 'rest-list index) 1)
           (bind-variable variable function)
           (unless (caddr parameter)
             (generate (list :global-function '%check-keys) function :value)
             (generate-variable variable function)
             (emit-constant function (cadddr parameter))
             (emit function '(call 2) -2)
             (emit function '(drop) -1)))
          ((:key)
           (generate-key variable (caddr parameter) (cadddr parameter) (nth 4 parameter)
                         (nth 5 parameter) function))
          ((:aux)
           (prepare-binding variable function)
           (generate (caddr parameter) function :value)
           (bind-variable variable function)))))))

(defun generate-optional (variable default supplied index function)
  "Emits the binding of the optional parameter VARIABLE to the argument of
INDEX, or to the value of the node DEFAULT, and of SUPPLIED, when it is not
NIL, to whether the argument was given."
  (let ((missing (new-label)) (done (new-label)) (start (depth function)))
    (prepare-binding variable function)
    (emit function (list 'push-fixnum index) 1)
    (emit function '(argument-count) 1)
    (emit function '(fixnum-lt-s) -1)
    (emit function (list 'jump-if-nil missing) -1)
    (emit function (list 'argument-ref index) 1)
    (when supplied (emit function '(push-t) 1))
    (emit function (list 'jump done) 0)
    (set-depth function (+ start (if (variable-special-p variable) 1 0)))
    (emit-label function missing)
    (generate default function :value)
    (when supplied (emit function '(push-nil) 1))
    (emit-label function done)
    (generate-bind-with-flag variable supplied function)))

(defun generate-key (variable default supplied keyword keys-variable function)
  "Emits the binding of the keyword parameter VARIABLE to the value of KEYWORD
in the list of keyword arguments in KEYS-VARIABLE, or to the value of the node
DEFAULT, and of SUPPLIED, when it is not NIL, to whether the keyword was given."
  (let ((missing (new-label)) (done (new-label)))
    (prepare-binding variable function)
    (let ((start (depth function)))
      (generate (list :global-function '%key-value) function :value)
      (generate-variable keys-variable function)
      (emit-constant function keyword)
      (emit function '(call 2) -2)
      (emit function '(dup) 1)
      (emit-constant function '%no-key)
      (emit function '(eq) -1)
      (emit function (list 'jump-if-not-nil missing) -1)
      (when supplied (emit function '(push-t) 1))
      (emit function (list 'jump done) 0)
      (set-depth function (+ start 1))
      (emit-label function missing)
      (emit function '(drop) -1)
      (generate default function :value)
      (when supplied (emit function '(push-nil) 1))
      (emit-label function done)
      (generate-bind-with-flag variable supplied function))))

;;; The run-time support of keyword parameters: the value of KEY in the list of
;;; keyword arguments LIST, or %NO-KEY when it is absent.
(defun %key-value (list key)
  "The value of KEY in the list of keyword arguments LIST, or %NO-KEY when it
is absent: run-time support of keyword parameters."
  (cond ((null list) (quote %no-key))
        ((eq (car list) key) (cadr list))
        (t (%key-value (cddr list) key))))

;;; Signals an error unless LIST is a list of keyword arguments with keys among
;;; KEYS, or other keys are allowed by :ALLOW-OTHER-KEYS.
(defun %check-keys (list keys)
  "Signals an error unless LIST is a list of keyword arguments with keys among
KEYS, or other keys are allowed by :ALLOW-OTHER-KEYS."
  (let ((allow (%key-value list :allow-other-keys)))
    (when (or (null allow) (eq allow (quote %no-key)))
      (%check-key-list list keys))))
(defun %check-key-list (list keys)
  "Signals a program error when LIST, a list of keyword arguments, has an odd
length or a key that is neither among KEYS nor :ALLOW-OTHER-KEYS."
  (cond ((null list) nil)
        ((null (cdr list)) (%program-error "Odd number of keyword arguments:" list))
        ((or (memq (car list) keys) (eq (car list) :allow-other-keys))
         (%check-key-list (cddr list) keys))
        (t (%program-error "Unknown keyword argument:" (car list)))))

;;; The value, then the flag when SUPPLIED, are on the stack.
(defun generate-bind-with-flag (variable supplied function)
  "Binds VARIABLE to the value on the stack, and SUPPLIED, when it is not NIL,
to the flag above the value."
  (if supplied
      (let ((flag (allocate-local function)))
        (emit function (list 'local-set flag) -1)
        (bind-variable variable function)
        (prepare-binding supplied function)
        (emit function (list 'local-ref flag) 1)
        (bind-variable supplied function))
      (bind-variable variable function)))

;;; Compilation of a function record into a code object.

(defun compile-function-record (function)
  "The code object of the function record FUNCTION: its parameters, its body in
tail context, and the undoing of special bindings of its parameters."
  (record-set function 5 nil)
  (record-set function 6 nil)
  (record-set function 7 0)
  (record-set function 8 0)
  (record-set function 9 nil)
  (generate-parameters function)
  (let ((specials (length (dynamic-entries function))))
    (if (= specials 0)
        (generate (record-ref function 2) function :tail)
        (progn (generate (record-ref function 2) function :multiple)
               (emit function (list 'unbind specials) 0)
               (emit function '(return) -1))))
  (let ((arguments (record-ref function 10)))
    (assemble-code (append (list (list 'check-arguments (car arguments) (cadr arguments))
                                 (list 'allocate-locals (record-ref function 7)))
                           (reverse (record-ref function 5)))
                   (record-ref function 6))))

;;; Assembly

(defun instruction-entry (name)
  "The entry of the VLM instruction NAME in *VLM-INSTRUCTIONS*; an error when
there is none."
  (or (assq name *vlm-instructions*) (error "Unknown instruction:" name)))
(defun instruction-length (instruction)
  "The length in octets of INSTRUCTION: 0 for the definition of a label."
  (if (eq (car instruction) :define)
      0
      (+ 1 (%sum-widths (cddr (instruction-entry (car instruction)))))))
(defun %sum-widths (operands)
  "The total width in octets of OPERANDS, entries whose first element is a
width in bits."
  (if (null operands) 0 (+ (ash (car (car operands)) -3) (%sum-widths (cdr operands)))))

;;; Returns an association list from label numbers to their offsets.
(defun label-offsets (instructions offset)
  "An association list from the numbers of the labels defined in INSTRUCTIONS
to their offsets, counting from OFFSET."
  (cond ((null instructions) nil)
        ((eq (car (car instructions)) :define)
         (cons (cons (cadr (car instructions)) offset) (label-offsets (cdr instructions) offset)))
        (t (label-offsets (cdr instructions) (+ offset (instruction-length (car instructions)))))))

(defun encode-instructions (instructions labels offset)
  "The octets of INSTRUCTIONS, the first at OFFSET, with the offsets of the
labels in LABELS."
  (cond ((null instructions) nil)
        ((eq (car (car instructions)) :define) (encode-instructions (cdr instructions) labels offset))
        (t (let* ((instruction (car instructions))
                  (entry (instruction-entry (car instruction)))
                  (end (+ offset (instruction-length instruction))))
             (append (cons (cadr entry)
                           (%encode-operands (cdr instruction) (cddr entry) labels end))
                     (encode-instructions (cdr instructions) labels end))))))
(defun %encode-operands (operands widths labels end)
  "The octets of OPERANDS, of WIDTHS: a label becomes its displacement from
END, the end of the instruction."
  (if (null operands)
      nil
      (let ((value (if (and (consp (car operands)) (eq (car (car operands)) :label))
                       (- (cdr (assoc (cadr (car operands)) labels)) end)
                       (car operands))))
        (append (%octets-of value (ash (car (car widths)) -3))
                (%encode-operands (cdr operands) (cdr widths) labels end)))))
(defun %octets-of (value count)
  "The COUNT low octets of VALUE, least significant first."
  (if (= count 0)
      nil
      (cons (logand value 255) (%octets-of (ash value -8) (- count 1)))))

;;; The code that NATIVE-HOOK returns for a new code object: the object itself,
;;; until 31-native.lisp gives it native code (plan decision 2.22).
(defun %native-hook (code)
  "The code that a new code object becomes: CODE itself, until 31-native.lisp
gives it native code (plan decision 2.22)."
  code)

(defun assemble-code (instructions constants)
  "A code object of INSTRUCTIONS and CONSTANTS."
  (%native-hook
   (%make-code (%list-to-octets (encode-instructions instructions (label-offsets instructions 0) 0))
               (%list-to-vector constants))))

;;; Entry points

(defun null-environment ()
  "The null lexical environment."
  (make-environment nil nil nil nil nil nil nil))

;;; Compiles the lambda expression FORM and returns a function.
(defun compile-lambda (form)
  "Compiles the lambda expression FORM and returns a function."
  (let ((node (convert-lambda form (null-environment) nil)))
    (%make-function (%compile-record (cadr node)))))

;;; Compiles and runs FORM as a function of no arguments.
(defun eval-compiled (form)
  "Compiles and runs FORM as a function of no arguments, and returns its
values."
  (funcall (compile-lambda (list 'lambda nil form))))

;;; Processes a top-level form: PROGN and EVAL-WHEN are processed form by form,
;;; and macros are expanded, so that a definition takes effect before the
;;; next form is compiled.
(defun compile-toplevel (form)
  "Processes the top-level FORM: PROGN and EVAL-WHEN are processed form by
form, and macros are expanded, so that a definition takes effect before the
next form is compiled."
  (cond ((and (consp form) (eq (car form) 'progn))
         (dolist (subform (cdr form)) (compile-toplevel subform)))
        ((and (consp form) (eq (car form) 'eval-when))
         (when (or (memq :execute (cadr form)) (memq :load-toplevel (cadr form)))
           (dolist (subform (cddr form)) (compile-toplevel subform))))
        ((and (consp form) (symbolp (car form)) (not (%special-form-p (car form)))
              (get (car form) '%macro-function))
         (compile-toplevel (funcall (get (car form) '%macro-function) form nil))
         (when (and *%recording-definitions* (eq (car form) 'defun) (symbolp (cadr form)))
           (record-definition (cadr form) form)))
        (t (eval-compiled form))))

;;; The definitions of the functions of the boot, which the optimizing
;;; compiler compiles again before the image is saved (design-specification,
;;; specification/compiler-ir-v0.md, section 1, item 2).
(%put '*%recording-definitions* '%special t)
(%put '*%core-definitions* '%special t)
(setq *%recording-definitions* t)
(setq *%core-definitions* nil)

(defun record-definition (name form)
  "Records the top-level DEFUN FORM of NAME, with the function it has made,
most recent first in *%CORE-DEFINITIONS*."
  (setq *%core-definitions* (cons (list name form (symbol-function-of name)) *%core-definitions*)))

(defun %compile-record (function)
  "The code object of the function record FUNCTION, of a function compiled at
top level; the optimizing compiler redefines it to compile by the SSA form."
  (compile-function-record function))

;;; Control does not continue after a transfer (THROW, GO, RETURN-FROM); the
;;; code that follows is unreachable, and its depth is that which CONTEXT
;;; expects of the node.
(defun end-transfer (function start context)
  "Sets the depth of FUNCTION after a transfer of control (THROW, GO or
RETURN-FROM) from START: the code that follows is unreachable, and its depth is
that which CONTEXT expects of the node."
  (set-depth function (+ start (if (memq context '(:value :multiple)) 1 0))))

;;; An inline primitive is one instruction, or a list of instructions that
;;; together pop the arguments and push the result.
(defun generate-primitive-instructions (instructions count function)
  "Emits the INSTRUCTIONS of an inline primitive of COUNT arguments, one
instruction or a list of instructions that together pop the arguments and push
the result."
  (if (consp instructions)
      (progn (dolist (instruction instructions)
               (emit function (if (consp instruction) instruction (list instruction)) 0))
             (set-depth function (- (+ (depth function) 1) count)))
      (emit function (list instructions) (- 1 count))))

;;; The run-time support of PROGV, compiled by the compiler: binds each symbol
;;; of SYMBOLS to the corresponding element of VALUES, or makes it unbound, and
;;; returns the number of bindings; and undoes COUNT bindings.
(compile-toplevel
 '(defun %progv-bind (symbols values)
    "Binds each symbol of SYMBOLS to the corresponding element of VALUES, or
makes it unbound, and returns the number of bindings: run-time support of
PROGV."
    (if (null symbols)
        0
        (progn (%bind (car symbols) (if values (car values) (%unbound)))
               (+ 1 (%progv-bind (cdr symbols) (cdr values)))))))
(compile-toplevel
 '(defun %unbind (count)
    "Undoes COUNT special bindings: run-time support of PROGV."
    (unless (= count 0)
      (%unbind-one)
      (%unbind (- count 1)))))
