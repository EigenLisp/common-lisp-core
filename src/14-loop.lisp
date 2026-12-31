;;;; 14-loop.lisp
;;;; The extended LOOP facility (CLHS 6.1).
;;;;
;;;; Copyright (c) 2026 The EigenLisp Contributors. MIT License.
;;;;
;;;; A loop whose body holds only compound forms is the simple LOOP. Otherwise
;;;; the body is parsed into clauses, whose loop keywords are recognized by
;;;; their names, in any package. The expansion is
;;;;
;;;;   (BLOCK name
;;;;     (LET* (variables ...)
;;;;       (TAGBODY
;;;;         initially-forms
;;;;         first-iteration-forms
;;;;        next
;;;;         body-forms
;;;;         later-iteration-forms
;;;;         (GO next)
;;;;        %LOOP-EPILOGUE
;;;;         finally-forms
;;;;         (RETURN-FROM name result))))
;;;;
;;;; with the variables of clauses joined by AND bound in parallel. Each
;;;; iteration clause (FOR, AS, REPEAT) gives the forms of the first iteration
;;;; and of the later ones, each in three parts: a test before assignment,
;;;; assignments, and a test after them. The assignments of clauses joined by
;;;; AND are made in parallel. LOOP-FINISH goes to %LOOP-EPILOGUE.
;;;;
;;;; Declarations of the types of loop variables are accepted and ignored,
;;;; except that they choose the initial value of a variable that has none.

;;; The state of the parser and of the expansion

(defvar *%loop-tokens* nil "The tokens of the loop not yet parsed.")
(defvar *%loop-name* nil "The name of the block of the loop.")
(defvar *%loop-bindings* nil "Groups of bindings, (LET* . BINDINGS) or (LET . BINDINGS), reversed.")
(defvar *%loop-initially* nil "The forms of INITIALLY clauses, reversed.")
(defvar *%loop-finally* nil "The forms of FINALLY clauses, reversed.")
(defvar *%loop-first* nil "The forms of the first iteration, reversed.")
(defvar *%loop-step* nil "The forms of the later iterations, reversed.")
(defvar *%loop-body* nil "The forms of the body, reversed.")
(defvar *%loop-result* nil "The form of the result of a loop that ends normally.")
(defvar *%loop-accumulators* nil
  "The accumulators: lists (VARIABLE KIND TAIL FLAG), TAIL and FLAG being
hidden variables for collection and for MAXIMIZE and MINIMIZE.")
(defvar *%loop-default-accumulator* nil "The accumulator without INTO, or NIL.")
(defvar *%loop-variables* nil "The variables that the clauses of the loop bind.")
(defvar *%loop-terminators* nil "Whether the loop has an ALWAYS, NEVER or THEREIS clause.")

(defmacro loop-finish ()
  "Ends the innermost extended LOOP normally, through its epilogue."
  '(go %loop-epilogue))

;;; Tokens

(defun %loop-keyword-p (token &rest names)
  "True when TOKEN is a symbol named by one of NAMES."
  (and (symbolp token) token (member (symbol-name token) names :test #'string=) t))

(defun %loop-peek () (car *%loop-tokens*))
;;; An error in the syntax of a loop: a PROGRAM-ERROR, signaled when the loop
;;; is expanded.
(define-condition %loop-syntax-error (simple-condition program-error) ())

(defun %loop-pop ()
  (if *%loop-tokens*
      (pop *%loop-tokens*)
      (%loop-error "LOOP: the loop ends where a form is expected")))
(defun %loop-next-is (&rest names)
  "Pops the next token when it is one of the loop keywords NAMES."
  (when (and *%loop-tokens* (apply #'%loop-keyword-p (%loop-peek) names))
    (%loop-pop)
    t))
(defun %loop-error (message &rest arguments)
  (error '%loop-syntax-error :format-control message :format-arguments arguments))

;;; Variables

(defun %loop-pattern-variables (pattern)
  "The variables of the destructuring PATTERN, without NIL."
  (cond ((null pattern) nil)
        ((symbolp pattern) (list pattern))
        (t (append (%loop-pattern-variables (car pattern)) (%loop-pattern-variables (cdr pattern))))))

(defun %loop-note-variables (variables)
  "Records VARIABLES as bound by the loop; a variable bound twice is an error
(CLHS 6.1.1.7)."
  (dolist (variable variables)
    (when (member variable *%loop-variables*)
      (%loop-error "LOOP: the variable ~S is bound twice" variable))
    (push variable *%loop-variables*)))

(defun %loop-pattern-bindings (pattern form)
  "Bindings that give each variable of the destructuring PATTERN its part of
the value of FORM, a variable, which each binding reads."
  (cond ((null pattern) nil)
        ((symbolp pattern) (list (list pattern form)))
        (t (append (%loop-pattern-bindings (car pattern) `(car ,form))
                   (%loop-pattern-bindings (cdr pattern) `(cdr ,form))))))

(defun %loop-destructure (pattern value)
  "A form that assigns VALUE to the destructuring PATTERN."
  (cond ((null pattern) nil)
        ((symbolp pattern) `(setq ,pattern ,value))
        (t (let ((temporary (gensym "PART")))
             `(let ((,temporary ,value))
                ,(%loop-destructure (car pattern) `(car ,temporary))
                ,(%loop-destructure (cdr pattern) `(cdr ,temporary)))))))

(defun %loop-type-initial-value (type)
  "The initial value of a variable of TYPE that has none: 0 or 0.0 for the
numeric types, NIL otherwise."
  (cond ((member type '(fixnum integer bit unsigned-byte signed-byte rational real number)) 0)
        ((and (consp type) (member (car type) '(integer mod unsigned-byte signed-byte))) 0)
        ((member type '(float double-float single-float short-float long-float)) 0.0)
        (t nil)))

(defun %loop-typed-variables (pattern type)
  "Bindings of the variables of the destructuring PATTERN to the initial values
of their types, which TYPE, a type or a tree of types, gives."
  (cond ((null pattern) nil)
        ((symbolp pattern) (list (list pattern (%loop-type-initial-value type))))
        ((consp type)
         (append (%loop-typed-variables (car pattern) (car type))
                 (%loop-typed-variables (cdr pattern) (cdr type))))
        (t (append (%loop-typed-variables (car pattern) type)
                   (%loop-typed-variables (cdr pattern) type)))))

(defun %loop-parse-type ()
  "Pops and returns the type of a variable, when one follows: OF-TYPE and a
type, a simple type name, or a list of types for a destructuring variable."
  (cond ((%loop-next-is "OF-TYPE") (%loop-pop))
        ((and *%loop-tokens* (symbolp (%loop-peek))
              (member (%loop-peek) '(fixnum float t nil integer number)))
         (%loop-pop))
        (t nil)))

(defun %loop-parse-destructuring-type (pattern)
  "Pops the type of the destructuring PATTERN, a list of types, when one
follows it."
  (if (and (consp pattern) *%loop-tokens* (consp (%loop-peek)))
      (%loop-pop)
      (%loop-parse-type)))

(defun %loop-bind-group (kind bindings)
  "Adds a group of BINDINGS, bound in sequence (LET*) or in parallel (LET)."
  (push (cons kind bindings) *%loop-bindings*))

(defun %loop-bind (variable value)
  "Adds the binding of VARIABLE to VALUE in a group of its own."
  (%loop-bind-group 'let* (list (list variable value))))

;;; Iteration clauses. Each returns a list of six elements: the bindings, then
;;; the test, assignments and test of the first iteration, then those of the
;;; later iterations. An assignment is a list (PATTERN VALUE). A test is a
;;; form, or NIL.

(defun %loop-end-test (form) `(when ,form (go %loop-epilogue)))

(defun %loop-for-arithmetic (variable type first-preposition)
  "The FOR clause of VARIABLE that steps through numbers; a VARIABLE of NIL is
an unnamed variable (CLHS 6.1.2.1.1). The forms of FROM, TO and BY are
evaluated in the order in which they are written."
  (declare (ignore type))
  (when (null variable) (setq variable (gensym "FOR")))
  (let ((from-p nil) (by-p nil) (limit-kind nil) (direction nil) (preposition first-preposition)
        (limit-variable (gensym "LIMIT")) (by-variable (gensym "BY"))
        (bindings nil))
    (loop
      (let ((name (symbol-name preposition)))
        (cond ((member name '("FROM" "UPFROM" "DOWNFROM") :test #'string=)
               (push (list variable (%loop-pop)) bindings)
               (setq from-p t)
               (cond ((string= name "UPFROM") (setq direction :up))
                     ((string= name "DOWNFROM") (setq direction :down))))
              ((member name '("TO" "UPTO" "BELOW" "DOWNTO" "ABOVE") :test #'string=)
               (push (list limit-variable (%loop-pop)) bindings)
               (setq limit-kind name)
               (cond ((member name '("UPTO" "BELOW") :test #'string=) (setq direction (or direction :up)))
                     ((member name '("DOWNTO" "ABOVE") :test #'string=) (setq direction :down))))
              ((string= name "BY")
               (push (list by-variable (%loop-pop)) bindings)
               (setq by-p t))))
      (if (and *%loop-tokens*
               (%loop-keyword-p (%loop-peek) "FROM" "UPFROM" "DOWNFROM" "TO" "UPTO" "BELOW" "DOWNTO" "ABOVE" "BY"))
          (setq preposition (%loop-pop))
          (return)))
    (setq direction (or direction :up))
    (setq bindings (nreverse bindings))
    (unless from-p
      (if (eq direction :up)
          (push (list variable 0) bindings)
          (%loop-error "LOOP: no FROM for DOWNTO")))
    (unless by-p (setq bindings (append bindings (list (list by-variable 1)))))
    (let ((test (and limit-kind
                     (%loop-end-test
                      (cond ((string= limit-kind "BELOW") `(>= ,variable ,limit-variable))
                            ((string= limit-kind "ABOVE") `(<= ,variable ,limit-variable))
                            ;; TO is inclusive in the direction of the iteration.
                            ((eq direction :down) `(< ,variable ,limit-variable))
                            (t `(> ,variable ,limit-variable)))))))
      (list bindings
            nil nil test
            nil (list (list variable (if (eq direction :up) `(+ ,variable ,by-variable) `(- ,variable ,by-variable))))
            test))))


(defun %loop-for-in (pattern on)
  "The FOR clause of PATTERN IN a list, or ON its tails when ON is true."
  (let* ((tail (gensym "TAIL"))
         (list (%loop-pop))
         (step (if (%loop-next-is "BY") (%loop-pop) nil))
         (step-variable (and step (gensym "STEP")))
         (end (if on `(atom ,tail) `(endp ,tail)))
         (value (if on tail `(car ,tail))))
    (list (append (list (list tail list))
                  (if step (list (list step-variable step)) nil)
                  (mapcar (lambda (v) (list v nil)) (%loop-pattern-variables pattern)))
          (%loop-end-test end) (list (list pattern value)) nil
          `(progn (setq ,tail ,(if step `(funcall ,step-variable ,tail) `(cdr ,tail)))
                  ,(%loop-end-test end))
          (list (list pattern value)) nil)))

(defun %loop-for-equals (pattern)
  "The FOR clause of PATTERN = a form [THEN a form]."
  (let* ((first (%loop-pop))
         (then (if (%loop-next-is "THEN") (%loop-pop) first)))
    (list (mapcar (lambda (v) (list v nil)) (%loop-pattern-variables pattern))
          nil (list (list pattern first)) nil
          nil (list (list pattern then)) nil)))

(defun %loop-for-across (pattern)
  "The FOR clause of PATTERN ACROSS a vector."
  (let ((vector (gensym "VECTOR")) (index (gensym "INDEX")) (form (%loop-pop)))
    (list (append (list (list vector form) (list index 0))
                  (mapcar (lambda (v) (list v nil)) (%loop-pattern-variables pattern)))
          (%loop-end-test `(>= ,index (length ,vector))) (list (list pattern `(aref ,vector ,index))) nil
          `(progn (setq ,index (+ ,index 1)) ,(%loop-end-test `(>= ,index (length ,vector))))
          (list (list pattern `(aref ,vector ,index))) nil)))

(defun %loop-for-elements (pattern elements)
  "The FOR clause of PATTERN through the list that the form ELEMENTS makes
when the loop begins: the entries of a hash table or the symbols of a
package. An element of the list is a value, or for a hash table a cons of a
key and a value, of which PART selects (:KEY or :VALUE), and OTHER, when not
NIL, receives the other part."
  (let* ((tail (gensym "ELEMENTS")))
    (destructuring-bind (form part other) elements
      (flet ((value (selector) (case selector (:key `(car (car ,tail))) (:value `(cdr (car ,tail))) (t `(car ,tail))))
             (opposite (selector) (if (eq selector :key) :value :key)))
        (let ((assignments (append (list (list pattern (value part)))
                                   (if other (list (list other (value (opposite part)))) nil))))
          (list (append (list (list tail form))
                        (mapcar (lambda (v) (list v nil))
                                (append (%loop-pattern-variables pattern) (%loop-pattern-variables other))))
                (%loop-end-test `(endp ,tail)) assignments nil
                `(progn (setq ,tail (cdr ,tail)) ,(%loop-end-test `(endp ,tail)))
                assignments nil))))))

(defun %loop-hash-entries (table)
  "The entries of the hash table TABLE, as conses of a key and a value."
  (let ((entries nil))
    (maphash (lambda (key value) (push (cons key value) entries)) table)
    entries))

(defun %loop-package-symbols (package kind)
  "The symbols of PACKAGE: of KIND :SYMBOLS all accessible ones,
:PRESENT-SYMBOLS those present, :EXTERNAL-SYMBOLS the external ones."
  (let ((symbols nil) (package (find-package package)))
    (case kind
      (:external-symbols (do-external-symbols (symbol package) (push symbol symbols)))
      (:present-symbols (do-symbols (symbol package)
                          (when (eq (symbol-package symbol) package) (push symbol symbols))))
      (t (do-symbols (symbol package) (push symbol symbols))))
    symbols))

(defun %loop-for-being (pattern)
  "The FOR clause of PATTERN BEING the hash keys or values of a table, or the
symbols of a package."
  (%loop-next-is "EACH" "THE")
  (let* ((kind (symbol-name (%loop-pop)))
         (symbols (member kind '("SYMBOL" "SYMBOLS" "PRESENT-SYMBOL" "PRESENT-SYMBOLS"
                                 "EXTERNAL-SYMBOL" "EXTERNAL-SYMBOLS")
                          :test #'string=))
         ;; The package of the symbols is *PACKAGE* when none is given
         ;; (CLHS 6.1.2.1.7).
         (source (cond ((%loop-next-is "OF" "IN") (%loop-pop))
                       (symbols '*package*)
                       (t (%loop-error "LOOP: OF or IN expected")))))
    (cond ((member kind '("HASH-KEY" "HASH-KEYS" "HASH-VALUE" "HASH-VALUES") :test #'string=)
           (let* ((part (if (member kind '("HASH-KEY" "HASH-KEYS") :test #'string=) :key :value))
                  (other (when (%loop-next-is "USING")
                           (let ((using (%loop-pop)))
                             (%loop-note-variables (%loop-pattern-variables (second using)))
                             (second using)))))
             (%loop-for-elements pattern (list `(%loop-hash-entries ,source) part other))))
          ((member kind '("SYMBOL" "SYMBOLS" "PRESENT-SYMBOL" "PRESENT-SYMBOLS"
                          "EXTERNAL-SYMBOL" "EXTERNAL-SYMBOLS")
                   :test #'string=)
           (let ((selector (cond ((search "EXTERNAL" kind) :external-symbols)
                                 ((search "PRESENT" kind) :present-symbols)
                                 (t :symbols))))
             (%loop-for-elements pattern (list `(%loop-package-symbols ,source ,selector) nil nil))))
          (t (%loop-error "LOOP: unknown iteration path ~A" kind)))))

(defun %loop-for-clause ()
  "Parses one FOR or AS subclause, after its keyword: a variable, its type and
its iteration."
  (let* ((pattern (%loop-pop))
         (type (%loop-parse-destructuring-type pattern))
         (preposition (%loop-pop)))
    (declare (ignore type))
    (%loop-note-variables (%loop-pattern-variables pattern))
    (cond ((%loop-keyword-p preposition "FROM" "UPFROM" "DOWNFROM" "TO" "UPTO" "BELOW" "DOWNTO" "ABOVE" "BY")
           (%loop-for-arithmetic pattern type preposition))
          ((%loop-keyword-p preposition "IN") (%loop-for-in pattern nil))
          ((%loop-keyword-p preposition "ON") (%loop-for-in pattern t))
          ((%loop-keyword-p preposition "=") (%loop-for-equals pattern))
          ((%loop-keyword-p preposition "ACROSS") (%loop-for-across pattern))
          ((%loop-keyword-p preposition "BEING") (%loop-for-being pattern))
          (t (%loop-error "LOOP: unknown FOR preposition ~S" preposition)))))

(defun %loop-repeat-clause ()
  "The REPEAT clause, as an iteration clause of its own."
  (let ((count (gensym "COUNT")) (form (%loop-pop)))
    (list (list (list count form))
          (%loop-end-test `(<= ,count 0)) nil nil
          `(progn (setq ,count (- ,count 1)) ,(%loop-end-test `(<= ,count 0)))
          nil nil)))

(defun %loop-assignments (assignments)
  "Forms that make ASSIGNMENTS in parallel: each value is computed before any
pattern is assigned."
  (cond ((null assignments) nil)
        ((null (cdr assignments)) (list (%loop-destructure (first (car assignments)) (second (car assignments)))))
        (t (let ((temporaries (mapcar (lambda (a) (gensym "NEW")) assignments)))
             (list `(let ,(mapcar (lambda (temporary assignment) (list temporary (second assignment)))
                                  temporaries assignments)
                      ,@(mapcar (lambda (temporary assignment) (%loop-destructure (first assignment) temporary))
                                temporaries assignments)))))))

(defun %loop-iteration-group (parser)
  "Parses iteration subclauses with PARSER, joined by AND, and adds their
bindings and the forms of their iterations."
  (let ((clauses (list (funcall parser))))
    (loop (if (%loop-next-is "AND") (push (funcall parser) clauses) (return)))
    (setq clauses (nreverse clauses))
    (%loop-bind-group (if (cdr clauses) 'let 'let*) (mapcan (lambda (c) (copy-list (first c))) clauses))
    (dolist (part (list (list 1 '*%loop-first*) (list 4 '*%loop-step*)))
      (let ((index (first part)) (forms nil))
        (dolist (clause clauses) (when (nth index clause) (push (nth index clause) forms)))
        (dolist (form (%loop-assignments (mapcan (lambda (c) (copy-list (nth (+ index 1) c))) clauses)))
          (push form forms))
        (dolist (clause clauses) (when (nth (+ index 2) clause) (push (nth (+ index 2) clause) forms)))
        (if (eq (second part) '*%loop-first*)
            (setq *%loop-first* (append forms *%loop-first*))
            (setq *%loop-step* (append forms *%loop-step*)))))))

;;; WITH

(defun %loop-with-clause ()
  "Parses WITH subclauses joined by AND, bound in parallel when there is more
than one. The variables of a destructuring pattern are bound, in a group
within that of the values, to their parts of its value, so that the forms of
later WITH clauses see them (CLHS 6.1.2.2)."
  (let ((bindings nil) (destructured nil))
    (loop
      (let* ((pattern (%loop-pop))
             (type (%loop-parse-destructuring-type pattern))
             (form-p (%loop-next-is "="))
             (value (if form-p (%loop-pop) (%loop-type-initial-value type))))
        (%loop-note-variables (%loop-pattern-variables pattern))
        (cond ((symbolp pattern) (push (list pattern value) bindings))
              (form-p
               (let ((temporary (gensym "WITH")))
                 (push (list temporary value) bindings)
                 (setq destructured (append destructured (%loop-pattern-bindings pattern temporary)))))
              ;; Without a form, each variable of the pattern takes the
              ;; initial value of its own type (CLHS 6.1.2.2).
              (t (dolist (binding (%loop-typed-variables pattern type)) (push binding bindings)))))
      (unless (%loop-next-is "AND") (return)))
    (%loop-bind-group (if (cdr bindings) 'let 'let*) (nreverse bindings))
    (when destructured (%loop-bind-group 'let* destructured))))

;;; Accumulation

(defun %loop-accumulator (variable kind &optional type)
  "The accumulator of VARIABLE, or of the default when VARIABLE is NIL, made
for KIND (:LIST, :NUMBER or :EXTREME) when there is none; a numeric one starts
at 0 of its TYPE."
  (let ((existing (if variable
                      (assoc variable *%loop-accumulators*)
                      *%loop-default-accumulator*)))
    (or existing
        (let* ((name (or variable (gensym "ACCUMULATOR")))
               (accumulator (list name kind (gensym "TAIL") (gensym "FIRST"))))
          (when variable (%loop-note-variables (list variable)))
          (push accumulator *%loop-accumulators*)
          (%loop-bind name (if (eq kind :number) (or (%loop-type-initial-value type) 0) nil))
          (%loop-bind (third accumulator) nil)
          (%loop-bind (fourth accumulator) t)
          (unless variable
            (setq *%loop-default-accumulator* accumulator)
            (setq *%loop-result* name))
          accumulator))))

(defun %loop-accumulation (keyword form)
  "The form that accumulates FORM by the accumulation clause KEYWORD."
  (let* ((into (when (%loop-next-is "INTO") (%loop-pop)))
         (kind (cond ((member keyword '("COLLECT" "COLLECTING" "APPEND" "APPENDING" "NCONC" "NCONCING")
                              :test #'string=)
                      :list)
                     ((member keyword '("MAXIMIZE" "MAXIMIZING" "MINIMIZE" "MINIMIZING") :test #'string=)
                      :extreme)
                     (t :number))))
    (destructuring-bind (variable kind tail first)
        (%loop-accumulator into kind (unless (eq kind :list) (%loop-parse-type)))
      (declare (ignore kind))
      (let ((value (gensym "VALUE")))
        (cond ((member keyword '("COLLECT" "COLLECTING") :test #'string=)
               `(let ((,value (list ,form)))
                  (if ,variable (setf (cdr ,tail) ,value) (setq ,variable ,value))
                  (setq ,tail ,value)))
              ((member keyword '("APPEND" "APPENDING" "NCONC" "NCONCING") :test #'string=)
               `(let ((,value ,(if (member keyword '("APPEND" "APPENDING") :test #'string=)
                                   `(copy-list ,form)
                                   form)))
                  (when ,value
                    (if ,variable (setf (cdr (last ,tail)) ,value) (setq ,variable ,value))
                    (setq ,tail (last ,value)))))
              ((member keyword '("COUNT" "COUNTING") :test #'string=)
               `(when ,form (setq ,variable (+ ,variable 1))))
              ((member keyword '("SUM" "SUMMING") :test #'string=)
               `(setq ,variable (+ ,variable ,form)))
              (t (let ((compare (if (member keyword '("MAXIMIZE" "MAXIMIZING") :test #'string=) '> '<)))
                   `(let ((,value ,form))
                      (when (or ,first (,compare ,value ,variable))
                        (setq ,variable ,value)
                        (setq ,first nil))))))))))

;;; Main clauses

(defvar *%loop-it* nil "The variable of the test of the innermost conditional, or NIL.")

(defun %loop-compound-forms ()
  "Pops the compound forms that follow, up to the next loop keyword."
  (let ((forms nil))
    (loop (if (and *%loop-tokens* (consp (%loop-peek))) (push (%loop-pop) forms) (return)))
    (nreverse forms)))

(defun %loop-form-or-it ()
  "Pops a form, or IT for the test of the innermost conditional."
  (let ((form (%loop-pop)))
    (if (and *%loop-it* (%loop-keyword-p form "IT")) *%loop-it* form)))

(defun %loop-selectable-clause ()
  "Parses a clause that a conditional may select, and returns its form."
  (let* ((token (%loop-pop))
         (name (and (symbolp token) token (symbol-name token))))
    (cond ((null name) (%loop-error "LOOP: a clause expected, not ~S" token))
          ((member name '("DO" "DOING") :test #'string=) `(progn ,@(%loop-compound-forms)))
          ((string= name "RETURN") `(return-from ,*%loop-name* ,(%loop-form-or-it)))
          ((member name '("COLLECT" "COLLECTING" "APPEND" "APPENDING" "NCONC" "NCONCING" "COUNT" "COUNTING"
                          "SUM" "SUMMING" "MAXIMIZE" "MAXIMIZING" "MINIMIZE" "MINIMIZING")
                   :test #'string=)
           (%loop-accumulation name (%loop-form-or-it)))
          ((member name '("IF" "WHEN" "UNLESS") :test #'string=) (%loop-conditional name))
          (t (%loop-error "LOOP: ~A is not a selectable clause" name)))))

(defun %loop-clauses-joined-by-and (&optional it)
  "Parses a selectable clause and those joined to it by AND. IT, the variable
of the test of a conditional, is the value of the loop keyword IT in the first
clause only; in the others IT is a variable (CLHS 6.1.6)."
  (let ((forms (list (let ((*%loop-it* it)) (%loop-selectable-clause)))))
    (loop (if (%loop-next-is "AND")
              (push (let ((*%loop-it* nil)) (%loop-selectable-clause)) forms)
              (return)))
    (nreverse forms)))

(defun %loop-conditional (keyword)
  "Parses the conditional clause of KEYWORD (IF, WHEN or UNLESS), after it."
  (let* ((test (%loop-pop))
         (it (gensym "IT"))
         (then (%loop-clauses-joined-by-and it))
         (else (when (%loop-next-is "ELSE") (%loop-clauses-joined-by-and it))))
    (%loop-next-is "END")
    `(let ((,it ,(if (string= keyword "UNLESS") `(not ,test) test)))
       (if ,it (progn ,@then) (progn ,@else)))))

(defun %loop-clause ()
  "Parses one clause of an extended loop."
  (let* ((token (%loop-peek))
         (name (and (symbolp token) token (symbol-name token))))
    (cond ((null name) (%loop-error "LOOP: a loop keyword expected, not ~S" token))
          ((member name '("FOR" "AS") :test #'string=)
           (%loop-pop) (%loop-iteration-group #'%loop-for-clause))
          ((string= name "REPEAT") (%loop-pop) (%loop-iteration-group #'%loop-repeat-clause))
          ((string= name "WITH") (%loop-pop) (%loop-with-clause))
          ((string= name "INITIALLY") (%loop-pop)
           (setq *%loop-initially* (append (reverse (%loop-compound-forms)) *%loop-initially*)))
          ((string= name "FINALLY") (%loop-pop)
           (setq *%loop-finally* (append (reverse (%loop-compound-forms)) *%loop-finally*)))
          ((string= name "WHILE") (%loop-pop) (push `(unless ,(%loop-pop) (go %loop-epilogue)) *%loop-body*))
          ((string= name "UNTIL") (%loop-pop) (push `(when ,(%loop-pop) (go %loop-epilogue)) *%loop-body*))
          ((string= name "ALWAYS") (%loop-pop) (setq *%loop-terminators* t)
           (push `(unless ,(%loop-pop) (return-from ,*%loop-name* nil)) *%loop-body*)
           (setq *%loop-result* (or *%loop-result* t)))
          ((string= name "NEVER") (%loop-pop) (setq *%loop-terminators* t)
           (push `(when ,(%loop-pop) (return-from ,*%loop-name* nil)) *%loop-body*)
           (setq *%loop-result* (or *%loop-result* t)))
          ((string= name "THEREIS") (%loop-pop) (setq *%loop-terminators* t)
           (let ((value (gensym "VALUE")))
             (push `(let ((,value ,(%loop-pop))) (when ,value (return-from ,*%loop-name* ,value)))
                   *%loop-body*)))
          (t (push (%loop-selectable-clause) *%loop-body*)))))

(defun %loop-nest-bindings (groups body)
  "BODY within the binding GROUPS, the first outermost."
  (if (null groups)
      body
      `(,(car (car groups)) ,(cdr (car groups)) ,(%loop-nest-bindings (cdr groups) body))))

(defun %extended-loop (tokens)
  "The expansion of the extended loop of TOKENS."
  (let ((*%loop-tokens* tokens) (*%loop-name* nil) (*%loop-bindings* nil) (*%loop-initially* nil)
        (*%loop-finally* nil) (*%loop-first* nil) (*%loop-step* nil) (*%loop-body* nil)
        (*%loop-result* nil) (*%loop-accumulators* nil) (*%loop-default-accumulator* nil)
        (*%loop-it* nil) (*%loop-variables* nil) (*%loop-terminators* nil) (next (gensym "NEXT")))
    (when (%loop-next-is "NAMED") (setq *%loop-name* (%loop-pop)))
    (loop (if *%loop-tokens* (%loop-clause) (return)))
    ;; ALWAYS, NEVER and THEREIS give the loop its result, as an accumulation
    ;; without INTO does (CLHS 6.1.4).
    (when (and *%loop-terminators* *%loop-default-accumulator*)
      (%loop-error "LOOP: ALWAYS, NEVER or THEREIS with an accumulation without INTO"))
    `(block ,*%loop-name*
       ,(%loop-nest-bindings
         (reverse *%loop-bindings*)
         `(tagbody
             ,@(reverse *%loop-initially*)
             ,@(reverse *%loop-first*)
             ,next
             ,@(reverse *%loop-body*)
             ,@(reverse *%loop-step*)
             (go ,next)
             %loop-epilogue
             ,@(reverse *%loop-finally*)
             (return-from ,*%loop-name* ,*%loop-result*))))))

(defmacro loop (&body body)
  "The simple LOOP when BODY holds only compound forms, and otherwise the
extended LOOP (CLHS 6.1)."
  (if (every #'consp body)
      (let ((top (gensym "TOP")))
        `(block nil (tagbody ,top (progn ,@body) (go ,top))))
      (%extended-loop body)))
