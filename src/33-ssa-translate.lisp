;;;; 33-ssa-translate.lisp
;;;; The translation of the high-level representation, the nodes that CONVERT
;;;; makes, into the SSA form (design-specification,
;;;; specification/compiler-ir-v0.md, section 3), by the algorithm of M. Braun,
;;;; S. Buchwald, S. Hack, R. Leissa, C. Mallon and A. Zwinkau, "Simple and
;;;; Efficient Construction of Static Single Assignment Form", CC 2013, LNCS
;;;; 7791, pp. 102-122.
;;;;
;;;; Copyright (c) 2026 The EigenLisp Contributors. MIT License.
;;;;
;;;; Each node is translated for what its context wants: :EFFECT, nothing;
;;;; :VALUE, one value; :MULTIPLE, a value or a values token; or :TAIL, a
;;;; terminator that returns from the function. A node after which control
;;;; does not continue leaves no current block, and its translation is :DEAD.
;;;;
;;;; A lexical variable is an SSA value, unless it lives in a cell: when it is
;;;; captured and assigned, or assigned within a frame (a catch, a block or
;;;; tagbody that is exited non-locally, or the protected form of
;;;; UNWIND-PROTECT) narrower than its binding, since the landing block of the
;;;; frame can be entered from any point within it.

(in-package :eigenlisp-system)

(defparameter *%ssa-values-type* '(values &rest t)
  "The type of a values token: all the values of a form.")

(defparameter *%ssa-call-type* '(:multiple-value-call)
  "The type of the value that MVC-OPEN defines: a MULTIPLE-VALUE-CALL being
made, which its MVC-PUSHes and its MVC-CALL name. It is not a Lisp object.")

(defstruct (%ssa-builder (:constructor %make-ssa-builder (record function)))
  "The state of the translation of the function record RECORD into the SSA
function FUNCTION: the CURRENT block, or NIL when control does not reach the
code being translated; BLOCKS made so far, most recent first; COUNTER, the
number of the last value; LABELS, the number of the last block; DEFINITIONS,
from each block to an alist from variables to their current values there;
SEALED, the blocks whose predecessors are all known; INCOMPLETE, from each
block not yet sealed to an alist from variables to the phi-functions made for
them there; DYNAMIC, the dynamic entries open, innermost first; CELLS, the
variables that live in cells; and TARGETS, an alist from the block and tagbody
records of local exits to what their exits need."
  record
  function
  current
  blocks
  (counter 0)
  (labels 0)
  (definitions (make-hash-table :test 'eq))
  (sealed nil)
  (incomplete (make-hash-table :test 'eq))
  (dynamic nil)
  (cells (make-hash-table :test 'eq))
  (targets nil))

;;; Blocks, values and instructions

(defun %ssa-new-value (builder &optional type)
  "A new value of BUILDER, of TYPE, or of type T."
  (let ((value (%make-ssa-value (incf (%ssa-builder-counter builder)))))
    (when type (setf (%ssa-value-type value) type))
    value))

(defun %ssa-new-block (builder)
  "A new block of BUILDER, with no predecessors and no terminator."
  (let ((block (%make-ssa-block (intern (format nil "B~D" (incf (%ssa-builder-labels builder)))
                                        :eigenlisp-system))))
    (push block (%ssa-builder-blocks builder))
    block))

(defun %ssa-token-p (value)
  "True when VALUE is a values token."
  (and (%ssa-value-p value) (equal (%ssa-value-type value) *%ssa-values-type*)))

(defun %ssa-emit (builder operator arguments &key (result t) type)
  "Appends to the current block of BUILDER the instruction OPERATOR of
ARGUMENTS, and returns the value it defines, of TYPE, or NIL when RESULT is
false."
  (let* ((value (and result (%ssa-new-value builder type)))
         (instruction (%make-ssa-instruction value operator arguments))
         (block (%ssa-builder-current builder)))
    (when value (setf (%ssa-value-definition value) instruction))
    (setf (%ssa-block-instructions block)
          (append (%ssa-block-instructions block) (list instruction)))
    value))

(defun %ssa-add-edge (from to)
  "Records FROM as a predecessor of TO."
  (unless (member from (%ssa-block-predecessors to))
    (setf (%ssa-block-predecessors to) (append (%ssa-block-predecessors to) (list from)))))

(defun %ssa-terminate (builder terminator &rest targets)
  "Ends the current block of BUILDER with TERMINATOR, whose successors are the
blocks TARGETS; afterwards there is no current block."
  (let ((block (%ssa-builder-current builder)))
    (setf (%ssa-block-terminator block) terminator)
    (dolist (target targets) (%ssa-add-edge block target))
    (setf (%ssa-builder-current builder) nil)))

(defun %ssa-jump (builder target)
  "Ends the current block of BUILDER with a jump to the block TARGET, when
there is a current block."
  (when (%ssa-builder-current builder)
    (%ssa-terminate builder (list 'jump (%ssa-block-label target)) target)))

(defun %ssa-start (builder block)
  "Makes BLOCK the current block of BUILDER."
  (setf (%ssa-builder-current builder) block))

;;; Variables, by Braun et al., section 2

(defun %ssa-write-variable (builder variable block value)
  "Records VALUE as the current value of VARIABLE in BLOCK."
  (let ((entry (assoc variable (gethash block (%ssa-builder-definitions builder)))))
    (if entry
        (setf (cdr entry) value)
        (push (cons variable value) (gethash block (%ssa-builder-definitions builder))))))

(defun %ssa-read-variable (builder variable block)
  "The current value of VARIABLE in BLOCK, which phi-functions join where
control from several blocks meets."
  (let ((entry (assoc variable (gethash block (%ssa-builder-definitions builder)))))
    (if entry (cdr entry) (%ssa-read-variable-recursive builder variable block))))

(defun %ssa-new-phi (builder block)
  "A new phi-function of BUILDER at the start of BLOCK, with no arguments."
  (let* ((value (%ssa-new-value builder))
         (phi (%make-ssa-phi value nil)))
    (setf (%ssa-value-definition value) phi)
    (setf (%ssa-block-phis block) (append (%ssa-block-phis block) (list phi)))
    phi))

(defun %ssa-read-variable-recursive (builder variable block)
  "The current value of VARIABLE in BLOCK, which does not define it: a
phi-function, completed when BLOCK is sealed, or the value in its only
predecessor, or a phi-function of the values in its predecessors."
  (let* ((predecessors (%ssa-block-predecessors block))
         (value (cond ((not (member block (%ssa-builder-sealed builder)))
                       (let ((phi (%ssa-new-phi builder block)))
                         (push (cons variable phi) (gethash block (%ssa-builder-incomplete builder)))
                         (%ssa-phi-result phi)))
                      ((and (null predecessors)
                            (eq block (car (last (%ssa-builder-blocks builder)))))
                       (error "The variable ~S has no value in the entry of ~S."
                              (variable-name variable) (%ssa-function-name (%ssa-builder-function builder))))
                      ;; A block that control cannot reach, such as a tag after a GO:
                      ;; an empty phi-function stands for the value, and goes with the
                      ;; block when the unreachable blocks are removed.
                      ((null predecessors) (%ssa-phi-result (%ssa-new-phi builder block)))
                      ((null (cdr predecessors))
                       (%ssa-read-variable builder variable (first predecessors)))
                      (t (let ((phi (%ssa-new-phi builder block)))
                           ;; Written before its arguments are read, which ends a cycle.
                           (%ssa-write-variable builder variable block (%ssa-phi-result phi))
                           (%ssa-add-phi-arguments builder variable phi block)
                           (%ssa-phi-result phi))))))
    (%ssa-write-variable builder variable block value)
    value))

(defun %ssa-add-phi-arguments (builder variable phi block)
  "Gives PHI, of VARIABLE in BLOCK, the value of VARIABLE in each predecessor
of BLOCK."
  (setf (%ssa-phi-arguments phi)
        (mapcar (lambda (predecessor)
                  (cons predecessor (%ssa-read-variable builder variable predecessor)))
                (%ssa-block-predecessors block))))

(defun %ssa-seal (builder block)
  "Records that all the predecessors of BLOCK are known, and completes the
phi-functions made in it while they were not."
  (push block (%ssa-builder-sealed builder))
  (dolist (entry (gethash block (%ssa-builder-incomplete builder)))
    (%ssa-add-phi-arguments builder (car entry) (cdr entry) block))
  (remhash block (%ssa-builder-incomplete builder)))

(defun %ssa-new-sealed-block (builder)
  "A new block of BUILDER, sealed: its predecessors must all be known before
its variables are read."
  (let ((block (%ssa-new-block builder)))
    (push block (%ssa-builder-sealed builder))
    block))

(defun %ssa-cell-p (builder variable)
  "True when VARIABLE lives in a cell."
  (or (variable-boxed-p variable) (gethash variable (%ssa-builder-cells builder))))

(defun %ssa-read-lexical (builder variable)
  "The value of the lexical VARIABLE in the current block."
  (let ((value (%ssa-read-variable builder variable (%ssa-builder-current builder))))
    (if (%ssa-cell-p builder variable)
        (%ssa-emit builder 'cell-ref (list value))
        value)))

(defun %ssa-assign (builder variable value)
  "Stores VALUE in the lexical VARIABLE in the current block."
  (if (%ssa-cell-p builder variable)
      (%ssa-emit builder 'cell-set
                 (list (%ssa-read-variable builder variable (%ssa-builder-current builder)) value)
                 :result nil)
      (%ssa-write-variable builder variable (%ssa-builder-current builder) value)))

(defun %ssa-bind (builder variable value)
  "Binds VARIABLE to VALUE: a special binding, a new cell, or an SSA value."
  (cond ((variable-special-p variable)
         (%ssa-emit builder 'bind (list (variable-name variable) value) :result nil)
         (push (list :bind (variable-name variable)) (%ssa-builder-dynamic builder)))
        ((%ssa-cell-p builder variable)
         (%ssa-write-variable builder variable (%ssa-builder-current builder)
                              (%ssa-emit builder 'make-cell (list value))))
        (t (%ssa-write-variable builder variable (%ssa-builder-current builder) value))))

;;; Variables that live in cells because of frames

(defun %ssa-frame-variables (record)
  "The variables of the function record RECORD that are assigned within a
frame narrower than their binding: those whose values the landing block of the
frame cannot take from the block that opens it."
  (let ((depths (make-hash-table :test 'eq))
        (found nil))
    (labels ((bind (variable depth) (setf (gethash variable depths) depth))
             (walk (node depth)
               (case (car node)
                 ((:set-variable)
                  (let ((bound (gethash (cadr node) depths)))
                    (when (and bound (> depth bound)) (pushnew (cadr node) found)))
                  (walk (caddr node) depth))
                 ((:set-special) (walk (caddr node) depth))
                 ((:call :multiple-value-call) (walk (cadr node) depth) (walk-all (caddr node) depth))
                 ((:primitive :values) (walk-all (if (eq (car node) :values) (cadr node) (caddr node)) depth))
                 ((:if) (walk (cadr node) depth) (walk (caddr node) depth) (walk (cadddr node) depth))
                 ((:progn) (walk-all (cadr node) depth))
                 ((:let :labels)
                  (dolist (pair (cadr node))
                    (walk (cdr pair) depth)
                    (bind (car pair) depth))
                  (walk (caddr node) depth))
                 ((:block) (walk (caddr node) (if (record-ref (cadr node) 2) (1+ depth) depth)))
                 ((:return-from) (walk (caddr node) depth))
                 ((:tagbody)
                  (dolist (item (caddr node))
                    (unless (eq (car item) :tag)
                      (walk item (if (record-ref (cadr node) 1) (1+ depth) depth)))))
                 ((:catch) (walk (cadr node) depth) (walk (caddr node) (1+ depth)))
                 ((:throw :multiple-value-prog1) (walk (cadr node) depth) (walk (caddr node) depth))
                 ((:unwind-protect) (walk (cadr node) (1+ depth)) (walk (caddr node) depth))
                 ((:progv) (walk (cadr node) depth) (walk (caddr node) depth) (walk (cadddr node) depth))
                 ((:the) (walk (caddr node) depth))
                 (t nil)))
             (walk-all (nodes depth) (dolist (node nodes) (walk node depth))))
      (dolist (parameter (record-ref record 1))
        (case (car parameter)
          ((:optional :key) (walk (caddr parameter) 0))
          ((:aux) (walk (caddr parameter) 0)))
        nil)
      (dolist (entry (lambda-bound-variables (record-ref record 1)))
        (bind (cdr entry) 0))
      (walk (record-ref record 2) 0))
    found))

;;; Results

(defun %ssa-dead-p (result)
  "True when RESULT is that of a node after which control does not continue."
  (eq result :dead))

(defun %ssa-as-token (builder result)
  "RESULT as a values token: a single value is made into one."
  (if (%ssa-token-p result)
      result
      (%ssa-emit builder 'values (list result) :type *%ssa-values-type*)))

(defun %ssa-as-value (builder result)
  "The primary value of RESULT."
  (if (%ssa-token-p result) (%ssa-emit builder 'value-of (list result)) result))

(defun %ssa-finish (builder result want)
  "RESULT, a value or values token, as WANT wants it; for :TAIL, a return."
  (cond ((or (%ssa-dead-p result) (null (%ssa-builder-current builder))) :dead)
        ((eq want :effect) nil)
        ((eq want :value) (%ssa-as-value builder result))
        ((eq want :multiple) result)
        (t (%ssa-terminate builder (list 'return result)) :dead)))

(defun %ssa-inner-want (want)
  "What the body of a dynamic entry wants when its form wants WANT: in tail
position, all its values, which are returned after the entry ends."
  (if (eq want :tail) :multiple want))

(defun %ssa-merge (builder join arrivals want)
  "Starts the block JOIN, at which control arrives from ARRIVALS, a list of
(block . result) of what WANT wants, and returns the joined result: a
phi-function of the results when they differ, and always for values tokens,
which go from block to block on the stack only through a phi-function."
  (%ssa-start builder join)
  (cond ((null arrivals) (setf (%ssa-builder-current builder) nil) :dead)
        ((eq want :effect) nil)
        ((and (every (lambda (arrival) (eq (cdr arrival) (cdr (first arrivals)))) arrivals)
              (not (%ssa-token-p (cdr (first arrivals)))))
         (cdr (first arrivals)))
        (t (let ((phi (%ssa-new-phi builder join)))
             (setf (%ssa-phi-arguments phi) arrivals)
             (when (%ssa-token-p (cdr (first arrivals)))
               (setf (%ssa-value-type (%ssa-phi-result phi)) *%ssa-values-type*))
             (%ssa-phi-result phi)))))

(defun %ssa-arrive (builder join result want)
  "Ends the current block with a jump to JOIN, bringing RESULT, and returns
the arrival, (block . result), or NIL when control does not reach here. For
:MULTIPLE, the result is a values token, so that all arrivals agree."
  (let ((block (%ssa-builder-current builder)))
    (when (and block (not (%ssa-dead-p result)))
      (let ((result (if (eq want :multiple) (%ssa-as-token builder result) result)))
        (%ssa-jump builder join)
        (cons block result)))))

;;; Dynamic entries

(defun %ssa-unwind-to (builder entries)
  "Emits the ends of the dynamic entries of BUILDER that are open above
ENTRIES, for a local exit, innermost first, without closing them for the rest
of the translation."
  (loop for entry on (%ssa-builder-dynamic builder)
        until (eq entry entries)
        do (case (car (car entry))
             ((:bind) (%ssa-emit builder 'unbind (list (second (car entry))) :result nil))
             ((:catch) (%ssa-emit builder 'catch-close nil :result nil))
             ((:block) (%ssa-emit builder 'block-close nil :result nil))
             (t (error "A local exit cannot cross the dynamic entry ~S." (car entry))))))

(defun %ssa-close-bindings (builder count)
  "Emits the ends of the COUNT innermost dynamic entries of BUILDER, special
bindings, and closes them."
  (dotimes (i count)
    (let ((entry (pop (%ssa-builder-dynamic builder))))
      (%ssa-emit builder 'unbind (list (second entry)) :result nil))))

;;; Nodes

(defun %ssa-translate (builder node want)
  "Translates NODE into the current block of BUILDER for WANT, and returns its
result: NIL for :EFFECT, a value for :VALUE, a value or values token for
:MULTIPLE, or :DEAD when control does not continue after it."
  (if (null (%ssa-builder-current builder))
      :dead
      (case (car node)
        ((:constant)
         (%ssa-finish builder (%ssa-emit builder 'constant (list (cadr node))) want))
        ((:variable) (%ssa-finish builder (%ssa-read-lexical builder (cadr node)) want))
        ((:special)
         (%ssa-finish builder (%ssa-emit builder 'special-ref (list (cadr node))) want))
        ((:set-variable)
         (let ((value (%ssa-translate builder (caddr node) :value)))
           (if (%ssa-dead-p value)
               :dead
               (progn (%ssa-assign builder (cadr node) value)
                      (%ssa-finish builder value want)))))
        ((:set-special)
         (let ((value (%ssa-translate builder (caddr node) :value)))
           (if (%ssa-dead-p value)
               :dead
               (progn (%ssa-emit builder 'special-set (list (cadr node) value) :result nil)
                      (%ssa-finish builder value want)))))
        ((:global-function)
         (%ssa-finish builder (%ssa-emit builder 'global-function (list (cadr node))) want))
        ((:function) (%ssa-finish builder (%ssa-translate-closure builder (cadr node)) want))
        ((:call) (%ssa-translate-call builder node want))
        ((:primitive) (%ssa-translate-primitive builder node want))
        ((:if) (%ssa-translate-if builder node want))
        ((:progn)
         (let ((result nil))
           (do ((items (cadr node) (cdr items)))
               ((null items) result)
             (setq result (%ssa-translate builder (car items) (if (cdr items) :effect want)))
             (when (%ssa-dead-p result) (return :dead)))))
        ((:let) (%ssa-translate-let builder (cadr node) (caddr node) want))
        ((:labels) (%ssa-translate-labels builder (cadr node) (caddr node) want))
        ((:block) (%ssa-translate-block builder (cadr node) (caddr node) want))
        ((:return-from) (%ssa-translate-return-from builder (cadr node) (caddr node)))
        ((:tagbody) (%ssa-translate-tagbody builder (cadr node) (caddr node) want))
        ((:go) (%ssa-translate-go builder (cadr node) (caddr node)))
        ((:catch) (%ssa-translate-catch builder (cadr node) (caddr node) want))
        ((:throw)
         (let ((tag (%ssa-translate builder (cadr node) :value)))
           (unless (%ssa-dead-p tag)
             (let ((values (%ssa-translate builder (caddr node) :multiple)))
               (unless (%ssa-dead-p values)
                 ;; A single value is made a token, so that the count of values is one.
                 (%ssa-terminate builder (list 'throw tag (%ssa-as-token builder values))))))
           :dead))
        ((:unwind-protect)
         (%ssa-translate-unwind-protect builder (cadr node) (caddr node) want))
        ((:multiple-value-call) (%ssa-translate-multiple-value-call builder node want))
        ((:multiple-value-prog1) (%ssa-translate-multiple-value-prog1 builder node want))
        ((:values) (%ssa-translate-values builder (cadr node) want))
        ((:progv) (%ssa-translate-progv builder node want))
        ((:the) (%ssa-translate builder (caddr node) want))
        (t (error "The SSA translation does not know the node ~S." (car node))))))

(defun %ssa-translate-list (builder nodes)
  "The values of NODES, translated in order, or :DEAD."
  (let ((values nil))
    (dolist (node nodes (nreverse values))
      (let ((value (%ssa-translate builder node :value)))
        (when (%ssa-dead-p value) (return :dead))
        (push value values)))))

(defun %ssa-translate-call (builder node want)
  "Translates the :CALL NODE: a call of its callee, with the assumptions about
a global callee, or a tail call in tail position when no dynamic entry is
open."
  (let ((callee (%ssa-translate builder (cadr node) :value)))
    (if (%ssa-dead-p callee)
        :dead
        (let ((arguments (%ssa-translate-list builder (caddr node)))
              (assumptions (cadddr node)))
          (cond ((%ssa-dead-p arguments) :dead)
                ((and (eq want :tail) (null (%ssa-builder-dynamic builder)))
                 (%ssa-terminate builder (list* 'tail-call assumptions callee arguments))
                 :dead)
                (t (%ssa-finish builder
                                (%ssa-emit builder 'call (list* assumptions callee arguments)
                                           :type *%ssa-values-type*)
                                want)))))))

(defun %ssa-primitive-name (instructions)
  "The name of the inline primitive whose instructions are INSTRUCTIONS."
  (car (find instructions *inline-primitives* :key #'caddr :test #'eq)))

(defun %ssa-translate-primitive (builder node want)
  "Translates the :PRIMITIVE NODE into the instruction named as the primitive."
  (let ((arguments (%ssa-translate-list builder (caddr node))))
    (if (%ssa-dead-p arguments)
        :dead
        (%ssa-finish builder
                     (%ssa-emit builder (%ssa-primitive-name (cadr node)) arguments
                                :type (and (memq (cadr node) *multiple-value-instructions*)
                                           *%ssa-values-type*))
                     want))))

(defun %ssa-translate-if (builder node want)
  "Translates the :IF NODE into a branch to two blocks and, unless in tail
position, a join."
  (let ((test (%ssa-translate builder (cadr node) :value)))
    (if (%ssa-dead-p test)
        :dead
        (let ((then (%ssa-new-sealed-block builder))
              (else (%ssa-new-sealed-block builder)))
          (%ssa-terminate builder (list 'branch test (%ssa-block-label then) (%ssa-block-label else))
                          then else)
          (if (eq want :tail)
              (progn (%ssa-start builder then)
                     (%ssa-translate builder (caddr node) :tail)
                     (%ssa-start builder else)
                     (%ssa-translate builder (cadddr node) :tail)
                     :dead)
              (let ((join (%ssa-new-block builder))
                    (arrivals nil))
                (%ssa-start builder then)
                (let ((arrival (%ssa-arrive builder join (%ssa-translate builder (caddr node) want) want)))
                  (when arrival (push arrival arrivals)))
                (%ssa-start builder else)
                (let ((arrival (%ssa-arrive builder join (%ssa-translate builder (cadddr node) want) want)))
                  (when arrival (push arrival arrivals)))
                (%ssa-seal builder join)
                (%ssa-merge builder join (nreverse arrivals) want)))))))

(defun %ssa-translate-let (builder pairs body want)
  "Translates a :LET of PAIRS, (variable . node): the values in order, then the
bindings, then BODY; special bindings end after BODY."
  (let ((values (%ssa-translate-list builder (mapcar #'cdr pairs))))
    (if (%ssa-dead-p values)
        :dead
        (let ((specials (count-if (lambda (pair) (variable-special-p (car pair))) pairs)))
          (loop for pair in pairs for value in values do (%ssa-bind builder (car pair) value))
          (if (= specials 0)
              (%ssa-translate builder body want)
              (let ((result (%ssa-translate builder body (%ssa-inner-want want))))
                (if (%ssa-dead-p result)
                    (progn (setf (%ssa-builder-dynamic builder)
                                 (nthcdr specials (%ssa-builder-dynamic builder)))
                           :dead)
                    (progn (%ssa-close-bindings builder specials)
                           (%ssa-finish builder result want)))))))))

(defun %ssa-translate-labels (builder pairs body want)
  "Translates a :LABELS of PAIRS, (variable . function node): each variable
is a cell, made first, so that the functions can refer to each other."
  (dolist (pair pairs)
    (%ssa-bind builder (car pair) (%ssa-emit builder 'constant (list nil))))
  (dolist (pair pairs)
    (%ssa-assign builder (car pair) (%ssa-translate builder (cdr pair) :value)))
  (%ssa-translate builder body want))

(defun %ssa-translate-closure (builder record)
  "A closure of the function record RECORD, translated as a function nested
in that of BUILDER, over the values or cells of its free variables."
  (let* ((function (%ssa-builder-function builder))
         (nested (%ssa-translate-function record))
         (index (length (%ssa-function-nested function))))
    (setf (%ssa-function-nested function) (append (%ssa-function-nested function) (list nested)))
    (%ssa-emit builder 'closure
               (cons index (mapcar (lambda (variable)
                                     (%ssa-read-variable builder variable (%ssa-builder-current builder)))
                                   (function-free record))))))

(defun %ssa-translate-values (builder nodes want)
  "Translates a :VALUES of NODES: a values token of their values, or for one
value the first, or NIL."
  (let ((values (%ssa-translate-list builder nodes)))
    (cond ((%ssa-dead-p values) :dead)
          ((eq want :effect) nil)
          ((eq want :value)
           (if values (first values) (%ssa-emit builder 'constant (list nil))))
          (t (%ssa-finish builder (%ssa-emit builder 'values values :type *%ssa-values-type*) want)))))

(defun %ssa-translate-multiple-value-call (builder node want)
  "Translates a :MULTIPLE-VALUE-CALL: MVC-OPEN of the callee, which defines the
call being made, then MVC-PUSH of the values token of each argument form, as
soon as it is made, then MVC-CALL, which calls the callee with all the values
pushed. MVC-PUSH and MVC-CALL name the call they belong to, which may be
opened in another block."
  (let ((callee (%ssa-translate builder (cadr node) :value)))
    (if (%ssa-dead-p callee)
        :dead
        (let ((call (%ssa-emit builder 'mvc-open (list callee) :type *%ssa-call-type*)))
          (dolist (argument (caddr node))
            (let ((result (%ssa-translate builder argument :multiple)))
              (when (%ssa-dead-p result) (return-from %ssa-translate-multiple-value-call :dead))
              (%ssa-emit builder 'mvc-push (list call (%ssa-as-token builder result)) :result nil)))
          (%ssa-finish builder (%ssa-emit builder 'mvc-call (list call) :type *%ssa-values-type*) want)))))

(defun %ssa-translate-multiple-value-prog1 (builder node want)
  "Translates a :MULTIPLE-VALUE-PROG1: the values of the first form are saved
while the others run, unless only one value or none is wanted."
  (let ((first (%ssa-translate builder (cadr node) (if (eq want :effect) :effect (%ssa-inner-want want)))))
    (cond ((%ssa-dead-p first) :dead)
          ((%ssa-token-p first)
           (%ssa-emit builder 'save-values (list first) :result nil)
           (if (%ssa-dead-p (%ssa-translate builder (caddr node) :effect))
               :dead
               (%ssa-finish builder (%ssa-emit builder 'restore-values nil :type *%ssa-values-type*) want)))
          (t (if (%ssa-dead-p (%ssa-translate builder (caddr node) :effect))
                 :dead
                 (%ssa-finish builder first want))))))

(defun %ssa-translate-progv (builder node want)
  "Translates a :PROGV, as the current compiler does, through %PROGV-BIND and
%UNBIND."
  (let ((values (%ssa-translate-list builder (list (cadr node) (caddr node)))))
    (if (%ssa-dead-p values)
        :dead
        (let ((count (%ssa-emit builder 'value-of
                                (list (%ssa-emit builder 'call
                                                 (list* '(:global)
                                                        (%ssa-emit builder 'global-function '(%progv-bind))
                                                        values)
                                                 :type *%ssa-values-type*)))))
          (push (list :progv) (%ssa-builder-dynamic builder))
          (let ((result (%ssa-translate builder (cadddr node) (if (eq want :effect) :effect :multiple))))
            (pop (%ssa-builder-dynamic builder))
            (cond ((%ssa-dead-p result) :dead)
                  ((%ssa-token-p result)
                   ;; The call of %UNBIND would overwrite the values.
                   (%ssa-emit builder 'save-values (list result) :result nil)
                   (%ssa-unbind-progv builder count)
                   (%ssa-finish builder (%ssa-emit builder 'restore-values nil :type *%ssa-values-type*) want))
                  (t (%ssa-unbind-progv builder count)
                     (%ssa-finish builder result want))))))))

(defun %ssa-unbind-progv (builder count)
  "Emits the call of %UNBIND that undoes the COUNT bindings of a PROGV."
  (%ssa-emit builder 'call (list '(:global) (%ssa-emit builder 'global-function '(%unbind)) count)
             :type *%ssa-values-type*))

;;; Exits and frames

(defun %ssa-landing (builder landing)
  "Starts the landing block LANDING and returns the values token of the exit
that enters it."
  (%ssa-start builder landing)
  (%ssa-emit builder 'landing nil :type *%ssa-values-type*))

(defun %ssa-translate-block (builder record body want)
  "Translates a :BLOCK of RECORD and BODY. Its exits arrive at a join; a block
exited non-locally is a frame on a new cons, whose landing block arrives there
too."
  (let* ((inner (%ssa-inner-want want))
         (join (%ssa-new-block builder))
         (target (list record join inner nil (%ssa-builder-dynamic builder)))
         (arrivals nil))
    (push target (%ssa-builder-targets builder))
    (if (record-ref record 2)
        (let ((tag (%ssa-emit builder 'cons (list (%ssa-emit builder 'constant '(nil))
                                                  (%ssa-emit builder 'constant '(nil)))))
              (body-block (%ssa-new-sealed-block builder))
              (landing (%ssa-new-sealed-block builder)))
          (%ssa-bind builder (record-ref record 3) tag)
          (%ssa-terminate builder (list 'block-open tag (%ssa-block-label body-block) (%ssa-block-label landing))
                          body-block landing)
          (%ssa-start builder body-block)
          (push (list :block) (%ssa-builder-dynamic builder))
          (let ((result (%ssa-translate builder body inner)))
            (unless (%ssa-dead-p result) (%ssa-emit builder 'block-close nil :result nil))
            (pop (%ssa-builder-dynamic builder))
            (let ((arrival (%ssa-arrive builder join result inner)))
              (when arrival (push arrival arrivals))))
          (let* ((token (%ssa-landing builder landing))
                 (arrival (%ssa-arrive builder join (if (eq inner :value) (%ssa-as-value builder token) token)
                                       inner)))
            (when arrival (push arrival arrivals))))
        (let ((arrival (%ssa-arrive builder join (%ssa-translate builder body inner) inner)))
          (when arrival (push arrival arrivals))))
    (setf (%ssa-builder-targets builder) (remove target (%ssa-builder-targets builder)))
    (%ssa-seal builder join)
    (%ssa-finish builder (%ssa-merge builder join (append (fourth target) (nreverse arrivals)) inner) want)))

(defun %ssa-translate-return-from (builder record value)
  "Translates a :RETURN-FROM RECORD of VALUE: an exit to the tag of a block
exited non-locally, or a jump to the join of its block."
  (let ((target (assoc record (%ssa-builder-targets builder))))
    (if (record-ref record 2)
        (let ((tag (%ssa-read-lexical builder (record-ref record 3))))
          (let ((values (%ssa-translate builder value :multiple)))
            (unless (%ssa-dead-p values)
              ;; A single value is made a token, so that the count of values is one.
              (%ssa-terminate builder (list 'exit-to tag (%ssa-as-token builder values))))))
        (destructuring-bind (record join want arrivals entries) target
          (declare (ignore record arrivals))
          (let ((result (%ssa-translate builder value want)))
            (unless (%ssa-dead-p result)
              (%ssa-unwind-to builder entries)
              (let ((arrival (%ssa-arrive builder join result want)))
                (when arrival (push arrival (fourth target))))))))
    (setf (%ssa-builder-current builder) nil)
    :dead))

(defun %ssa-translate-tagbody (builder record items want)
  "Translates a :TAGBODY of RECORD and ITEMS: each tag starts a block, sealed
when the tagbody ends. A tagbody exited non-locally is a frame on a new cons,
whose landing block opens it again and continues at the tag of the index of
the exit."
  (let* ((tags (remove-if-not (lambda (item) (eq (car item) :tag)) items))
         (blocks (mapcar (lambda (tag) (declare (ignore tag)) (%ssa-new-block builder)) tags))
         (non-local (record-ref record 1))
         ;; Sealed at the end: the frame is opened again from it.
         (landing (and non-local (%ssa-new-block builder)))
         (tag nil))
    (when non-local
      (let ((body-block (%ssa-new-sealed-block builder)))
        (setq tag (%ssa-emit builder 'cons (list (%ssa-emit builder 'constant '(nil))
                                                 (%ssa-emit builder 'constant '(nil)))))
        (%ssa-bind builder (record-ref record 2) tag)
        (%ssa-terminate builder (list 'block-open tag (%ssa-block-label body-block) (%ssa-block-label landing))
                        body-block landing)
        (%ssa-start builder body-block)
        (push (list :block) (%ssa-builder-dynamic builder))))
    (push (list record blocks (%ssa-builder-dynamic builder)) (%ssa-builder-targets builder))
    (dolist (item items)
      (if (eq (car item) :tag)
          (let ((block (nth (cadr item) blocks)))
            (%ssa-jump builder block)
            (%ssa-start builder block))
          (%ssa-translate builder item :effect)))
    (when non-local
      (when (%ssa-builder-current builder) (%ssa-emit builder 'block-close nil :result nil))
      (pop (%ssa-builder-dynamic builder)))
    (let ((after (and (%ssa-builder-current builder) (%ssa-new-sealed-block builder))))
      (when after
        (%ssa-jump builder after))
      (when non-local
        (let ((index (%ssa-emit builder 'value-of (list (%ssa-landing builder landing)))))
          (loop for block in blocks
                for i from 0
                do (let ((next (%ssa-new-sealed-block builder))
                         (reopen (%ssa-new-sealed-block builder))
                         (test (%ssa-emit builder '%fixnum-equal (list index i))))
                     (%ssa-terminate builder (list 'branch test (%ssa-block-label reopen) (%ssa-block-label next))
                                     reopen next)
                     (%ssa-start builder reopen)
                     (%ssa-terminate builder (list 'block-open tag (%ssa-block-label block) (%ssa-block-label landing))
                                     block landing)
                     (%ssa-start builder next)))
          (%ssa-terminate builder (list 'unreachable))))
      (setf (%ssa-builder-targets builder) (remove record (%ssa-builder-targets builder) :key #'car))
      (when non-local (%ssa-seal builder landing))
      (dolist (block blocks) (%ssa-seal builder block))
      (if after
          (progn (%ssa-start builder after)
                 (%ssa-finish builder (%ssa-emit builder 'constant '(nil)) want))
          :dead))))

(defun %ssa-translate-go (builder record index)
  "Translates a :GO to the tag of INDEX in RECORD: an exit with the index to
the tag of a tagbody exited non-locally, or a jump to the block of the tag."
  (if (record-ref record 1)
      (%ssa-terminate builder (list 'exit-to (%ssa-read-lexical builder (record-ref record 2))
                                    (%ssa-emit builder 'constant (list index))))
      (destructuring-bind (blocks entries) (cdr (assoc record (%ssa-builder-targets builder)))
        (%ssa-unwind-to builder entries)
        (%ssa-jump builder (nth index blocks))))
  (setf (%ssa-builder-current builder) nil)
  :dead)

(defun %ssa-translate-catch (builder tag-node body want)
  "Translates a :CATCH: a frame on the tag, whose body and landing block arrive
at a join."
  (let ((tag (%ssa-translate builder tag-node :value)))
    (if (%ssa-dead-p tag)
        :dead
        (let* ((inner (if (eq want :effect) :effect :multiple))
               (body-block (%ssa-new-sealed-block builder))
               (landing (%ssa-new-sealed-block builder))
               (join (%ssa-new-block builder))
               (arrivals nil))
          (%ssa-terminate builder (list 'catch-open tag (%ssa-block-label body-block) (%ssa-block-label landing))
                          body-block landing)
          (%ssa-start builder body-block)
          (push (list :catch) (%ssa-builder-dynamic builder))
          (let ((result (%ssa-translate builder body inner)))
            (unless (%ssa-dead-p result) (%ssa-emit builder 'catch-close nil :result nil))
            (pop (%ssa-builder-dynamic builder))
            (let ((arrival (%ssa-arrive builder join result inner)))
              (when arrival (push arrival arrivals))))
          (let ((arrival (%ssa-arrive builder join (%ssa-landing builder landing) inner)))
            (when arrival (push arrival arrivals)))
          (%ssa-seal builder join)
          (%ssa-finish builder (%ssa-merge builder join (nreverse arrivals) inner) want)))))

(defun %ssa-translate-unwind-protect (builder protected cleanup want)
  "Translates an :UNWIND-PROTECT: a frame whose landing block is the cleanup,
which the protected form also reaches when it ends normally, its values saved;
the cleanup ends with CONTINUE-UNWIND, which goes on with an unwinding in
progress, or continues after the form, where the values are restored."
  (let* ((inner (if (eq want :effect) :effect :multiple))
         (body-block (%ssa-new-sealed-block builder))
         (cleanup-block (%ssa-new-block builder))
         (after (%ssa-new-sealed-block builder))
         (normal nil))
    (%ssa-terminate builder (list 'cleanup-open (%ssa-block-label body-block) (%ssa-block-label cleanup-block))
                    body-block cleanup-block)
    (%ssa-start builder body-block)
    (push (list :unwind-protect) (%ssa-builder-dynamic builder))
    (let ((result (%ssa-translate builder protected inner)))
      (pop (%ssa-builder-dynamic builder))
      (unless (%ssa-dead-p result)
        (when (eq inner :multiple)
          (%ssa-emit builder 'save-values (list (%ssa-as-token builder result)) :result nil))
        (%ssa-emit builder 'cleanup-close nil :result nil)
        (setq normal t)
        (%ssa-jump builder cleanup-block)))
    (%ssa-seal builder cleanup-block)
    (%ssa-start builder cleanup-block)
    (if (%ssa-dead-p (%ssa-translate builder cleanup :effect))
        :dead
        (progn (%ssa-terminate builder (list 'continue-unwind (%ssa-block-label after)) after)
               (%ssa-start builder after)
               (cond ((not normal) (%ssa-terminate builder (list 'unreachable)) :dead)
                     ((eq inner :effect) (%ssa-finish builder nil want))
                     (t (%ssa-finish builder (%ssa-emit builder 'restore-values nil :type *%ssa-values-type*)
                                     want)))))))

;;; Functions

(defun %ssa-bind-parameters (builder record)
  "Translates the lambda list of the function record RECORD into the entry of
BUILDER: the required parameters are those of the SSA function; the others are
taken from the arguments, with branches for their defaults."
  (let ((index 0)
        (parameters nil))
    (destructuring-bind (minimum maximum) (record-ref record 10)
      (%ssa-emit builder 'check-arguments (list minimum maximum) :result nil))
    (dolist (parameter (record-ref record 1))
      (let ((variable (cadr parameter)))
        (case (car parameter)
          ((:required)
           (let ((value (%ssa-new-value builder)))
             (setf (%ssa-value-definition value) (%ssa-builder-function builder))
             (push value parameters)
             (%ssa-bind builder variable value)
             (incf index)))
          ((:optional)
           (let ((count (%ssa-emit builder 'argument-count nil)))
             (%ssa-bind-defaulted builder variable (caddr parameter) (cadddr parameter)
                                  (%ssa-emit builder '%fixnum-less (list index count))
                                  (let ((i index)) (lambda () (%ssa-emit builder 'argument (list i))))))
           (incf index))
          ((:rest) (%ssa-bind builder variable (%ssa-emit builder 'rest-list (list index))))
          ((:keys)
           (%ssa-bind builder variable (%ssa-emit builder 'rest-list (list index)))
           (unless (caddr parameter)
             (%ssa-emit builder 'call (list '(:global) (%ssa-emit builder 'global-function '(%check-keys))
                                            (%ssa-read-lexical builder variable)
                                            (%ssa-emit builder 'constant (list (cadddr parameter))))
                        :type *%ssa-values-type*)))
          ((:key)
           (let* ((found (%ssa-emit builder 'value-of
                                    (list (%ssa-emit builder 'call
                                                     (list '(:global)
                                                           (%ssa-emit builder 'global-function '(%key-value))
                                                           (%ssa-read-lexical builder (nth 5 parameter))
                                                           (%ssa-emit builder 'constant (list (nth 4 parameter))))
                                                     :type *%ssa-values-type*))))
                  (absent (%ssa-emit builder 'eq (list found (%ssa-emit builder 'constant '(%no-key))))))
             (%ssa-bind-defaulted builder variable (caddr parameter) (cadddr parameter)
                                  (%ssa-emit builder 'eq (list absent (%ssa-emit builder 'constant '(nil))))
                                  (lambda () found))))
          ((:aux) (%ssa-bind builder variable (%ssa-translate builder (caddr parameter) :value))))))
    (setf (%ssa-function-parameters (%ssa-builder-function builder)) (nreverse parameters))))

(defun %ssa-bind-defaulted (builder variable default supplied present-p present)
  "Binds VARIABLE to the value that the function PRESENT returns when the value
PRESENT-P is true, else to the value of the node DEFAULT; and SUPPLIED, when
it is not NIL, to whether it was present."
  (let ((given (%ssa-new-sealed-block builder))
        (missing (%ssa-new-sealed-block builder))
        (join (%ssa-new-block builder)))
    (%ssa-terminate builder (list 'branch present-p (%ssa-block-label given) (%ssa-block-label missing))
                    given missing)
    (let ((values nil) (flags nil))
      (%ssa-start builder given)
      (let ((value (funcall present)))
        (push (cons (%ssa-builder-current builder) (%ssa-emit builder 'constant '(t))) flags)
        (push (%ssa-arrive builder join value :value) values))
      (%ssa-start builder missing)
      (let ((value (%ssa-translate builder default :value)))
        (unless (%ssa-dead-p value)
          (push (cons (%ssa-builder-current builder) (%ssa-emit builder 'constant '(nil))) flags)
          (push (%ssa-arrive builder join value :value) values)))
      (%ssa-seal builder join)
      (let ((value (%ssa-merge builder join (nreverse values) :value)))
        (unless (%ssa-dead-p value)
          (%ssa-bind builder variable value)
          (when supplied
            (%ssa-bind builder supplied
                       (if (cdr flags)
                           (let ((flag (%ssa-new-phi builder join)))
                             (setf (%ssa-phi-arguments flag) (nreverse flags))
                             (%ssa-phi-result flag))
                           (cdr (first flags))))))))))

(defun %ssa-translate-function (record)
  "The SSA function of the function record RECORD, with the functions nested
in it, its variables translated by Braun et al. and its trivial phi-functions
removed."
  (let* ((function (%make-ssa-function (record-ref record 4) nil nil))
         (builder (%make-ssa-builder record function))
         (entry (%ssa-new-sealed-block builder)))
    (dolist (variable (%ssa-frame-variables record))
      (setf (gethash variable (%ssa-builder-cells builder)) t))
    (%ssa-start builder entry)
    (loop for variable in (function-free record)
          for index from 0
          do (%ssa-write-variable builder variable entry (%ssa-emit builder 'closure-ref (list index))))
    (%ssa-bind-parameters builder record)
    (let ((specials (length (%ssa-builder-dynamic builder))))
      (if (= specials 0)
          (%ssa-translate builder (record-ref record 2) :tail)
          (let ((result (%ssa-translate builder (record-ref record 2) :multiple)))
            (unless (%ssa-dead-p result)
              (%ssa-close-bindings builder specials)
              (%ssa-finish builder result :tail)))))
    (setf (%ssa-function-blocks function) (reverse (%ssa-builder-blocks builder)))
    (%ssa-finish-function function)
    function))

;;; Cleaning up

(defun %ssa-finish-function (function)
  "Removes from FUNCTION the blocks not reachable from its entry and the
arguments of phi-functions from them, then its trivial phi-functions, and
returns FUNCTION."
  (let* ((reachable (%ssa-reverse-postorder function))
         (blocks (remove-if-not (lambda (block) (member block reachable)) (%ssa-function-blocks function))))
    (setf (%ssa-function-blocks function) blocks)
    (%ssa-compute-predecessors function)
    (dolist (block blocks)
      (dolist (phi (%ssa-block-phis block))
        (setf (%ssa-phi-arguments phi)
              (remove-if-not (lambda (argument) (member (car argument) (%ssa-block-predecessors block)))
                             (%ssa-phi-arguments phi))))))
  (%ssa-remove-trivial-phis function)
  function)

(defun %ssa-remove-trivial-phis (function)
  "Removes the trivial phi-functions of FUNCTION, those whose arguments are one
value besides the phi-function itself, replacing each use of one with that
value, until none is left (Braun et al., sections 3.1 and 3.2)."
  (let ((replacements (make-hash-table :test 'eq)))
    (labels ((resolve (value)
               (let ((replacement (gethash value replacements)))
                 (if replacement (resolve replacement) value))))
      (loop with changed = t
            while changed
            do (setq changed nil)
               (dolist (block (%ssa-function-blocks function))
                 (dolist (phi (%ssa-block-phis block))
                   (let* ((result (%ssa-phi-result phi))
                          ;; A phi-function of values tokens carries them on the stack.
                          (others (if (%ssa-token-p result)
                                      (list result result)
                                      (remove-duplicates
                                       (remove result (mapcar (lambda (argument) (resolve (cdr argument)))
                                                              (%ssa-phi-arguments phi)))))))
                     (when (and (null (cdr others)) (not (gethash result replacements)) others)
                       (setf (gethash result replacements) (first others)
                             changed t))))))
      (flet ((rewrite (part) (if (%ssa-value-p part) (resolve part) part)))
        (dolist (block (%ssa-function-blocks function))
          (setf (%ssa-block-phis block)
                (remove-if (lambda (phi) (gethash (%ssa-phi-result phi) replacements))
                           (%ssa-block-phis block)))
          (dolist (phi (%ssa-block-phis block))
            (dolist (argument (%ssa-phi-arguments phi))
              (setf (cdr argument) (resolve (cdr argument)))))
          (dolist (instruction (%ssa-block-instructions block))
            (setf (%ssa-instruction-arguments instruction)
                  (mapcar #'rewrite (%ssa-instruction-arguments instruction))))
          (setf (%ssa-block-terminator block)
                (mapcar #'rewrite (%ssa-block-terminator block))))))))

(defun %ssa-translate-lambda (form)
  "The SSA function of the lambda expression FORM, in the null lexical
environment."
  (%ssa-translate-function (cadr (convert form (null-environment)))))
