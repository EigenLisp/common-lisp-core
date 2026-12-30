;;;; 35-ssa-bytecode.lisp
;;;; The generation of the VLM's bytecode from the SSA form (design-specification,
;;;; specification/compiler-ir-v0.md, section 4).
;;;;
;;;; Copyright (c) 2026 The EigenLisp Contributors. MIT License.
;;;;
;;;; The SSA form is taken out of SSA by copies: the critical edges out of a
;;;; BRANCH are split, and each phi-function becomes a parallel copy at the end
;;;; of each predecessor, its sources pushed in order and stored in reverse. A
;;;; value used once, by a later instruction of its block that takes it from
;;;; the top of the operand stack, stays on the stack, as the current
;;;; compiler's code keeps it; every other value lives in a frame local of its
;;;; own. A values token, which stands for the primary value on the stack and
;;;; the values area of the VLM, is never stored: it must be on top of the
;;;; stack where it is used, with nothing that can overwrite the values area
;;;; run since its definition (vlm-primitives-v0, values area); the translation
;;;; saves it with SAVE-VALUES where something must run in between.
;;;;
;;;; The instructions are emitted into a function record of the current
;;;; compiler and assembled by it.

(in-package :eigenlisp-system)

(defparameter *%ssa-transparent-operators*
  '(constant global-function closure-ref special-ref special-set bind unbind cell-ref cell-set
    value-of argument argument-count rest-list check-arguments catch-close block-close landing
    car cdr eq %fixnum-add %fixnum-sub %fixnum-less %fixnum-less-equal %fixnum-equal
    %fixnum-logand %fixnum-logior %fixnum-logxor %fixnum-shift %tag-of %widetag-of %object-ref
    %character-code %symbol-value)
  "The operators of the SSA form that cannot overwrite the values area: they
neither call nor allocate. Any other operator may.")

(defparameter *%ssa-stack-barriers* '(save-values restore-values mvc-open mvc-push mvc-call)
  "The operators that keep values of their own on the operand stack, which a
value of the SSA form must not cross.")

;;; Uses

(defun %ssa-phi-arguments-from (block successor)
  "The arguments that the phi-functions of SUCCESSOR take from BLOCK, in
order, each (phi . value)."
  (mapcar (lambda (phi) (cons phi (cdr (assoc block (%ssa-phi-arguments phi)))))
          (%ssa-block-phis successor)))

(defun %ssa-successor-blocks (block function)
  "The blocks to which the terminator of BLOCK of FUNCTION transfers control."
  (%ssa-successors block (%ssa-function-blocks function)))

(defun %ssa-token-argument (block successor)
  "The values token that BLOCK brings to the phi-function of tokens of
SUCCESSOR, or NIL."
  (cdr (find-if (lambda (pair) (%ssa-token-p (%ssa-phi-result (car pair))))
                (%ssa-phi-arguments-from block successor))))

(defun %ssa-terminator-operands (block function)
  "The operands that the terminator of BLOCK takes from the stack, in order:
for a jump, the values token it brings to its successor."
  (let ((terminator (%ssa-block-terminator block)))
    (case (car terminator)
      ((jump) (let ((token (%ssa-token-argument block (first (%ssa-successor-blocks block function)))))
                (and token (list token))))
      ((branch return catch-open block-open) (list (second terminator)))
      ((tail-call) (cddr terminator))
      ((throw exit-to) (list (third terminator)))
      (t nil))))

(defun %ssa-instruction-operands (instruction)
  "The operands that INSTRUCTION takes from the stack, in order: values, and
constants, which are pushed. The arguments that are immediate operands of the
instruction are not among them."
  (let ((arguments (%ssa-instruction-arguments instruction)))
    (case (%ssa-instruction-operator instruction)
      ((constant global-function special-ref closure-ref argument rest-list check-arguments unbind
        catch-close block-close cleanup-close argument-count landing mvc-call restore-values)
       nil)
      ;; The call being made is not on the stack: its local counts the values.
      ((mvc-push) (cdr arguments))
      ((call) (cdr arguments))
      ;; The values of a closure go above its code object, pushed from locals.
      ((closure) nil)
      (t arguments))))

(defun %ssa-count-uses (function)
  "A hash table from each value of FUNCTION to the number of its uses, by
instructions, terminators and phi-functions."
  (let ((uses (make-hash-table :test 'eq)))
    (flet ((use (part) (when (%ssa-value-p part) (incf (gethash part uses 0)))))
      (dolist (block (%ssa-function-blocks function))
        (dolist (phi (%ssa-block-phis block))
          (dolist (argument (%ssa-phi-arguments phi)) (use (cdr argument))))
        (dolist (instruction (%ssa-block-instructions block))
          (mapc #'use (%ssa-instruction-arguments instruction)))
        (mapc #'use (cdr (%ssa-block-terminator block)))))
    uses))

;;; Critical edges

(defun %ssa-split-critical-edges (function)
  "Splits each edge from a block that ends in BRANCH to a block with
phi-functions and more than one predecessor, by a block that jumps, so that the
copies of the edge have a place of their own."
  (let ((counter 0))
    (dolist (block (copy-list (%ssa-function-blocks function)))
      (let ((terminator (%ssa-block-terminator block)))
        (when (eq (car terminator) 'branch)
          (dolist (position '(2 3))
            (let ((target (%ssa-find-block (nth position terminator) (%ssa-function-blocks function))))
              (when (and (%ssa-block-phis target) (cdr (%ssa-block-predecessors target)))
                (let ((edge (%make-ssa-block (intern (format nil "E~D" (incf counter)) :eigenlisp-system))))
                  (setf (%ssa-block-terminator edge) (list 'jump (%ssa-block-label target))
                        (nth position terminator) (%ssa-block-label edge))
                  (dolist (phi (%ssa-block-phis target))
                    (let ((argument (assoc block (%ssa-phi-arguments phi))))
                      (when argument (setf (car argument) edge))))
                  (setf (%ssa-function-blocks function)
                        (append (%ssa-function-blocks function) (list edge))))))))))
    (%ssa-compute-predecessors function)
    function))

;;; Stack scheduling

(defun %ssa-stack-candidates (function uses)
  "The values of FUNCTION that may stay on the stack: each used once, by a
later instruction or the terminator of its block that takes it as an operand.
The tag of THROW and EXIT-TO is pushed under the values, so it is not one."
  (let ((candidates (make-hash-table :test 'eq)))
    (dolist (block (%ssa-function-blocks function) candidates)
      (let ((defined nil))
        (dolist (phi (%ssa-block-phis block))
          (when (%ssa-token-p (%ssa-phi-result phi)) (push (%ssa-phi-result phi) defined)))
        (flet ((consider (operands)
                 (dolist (operand operands)
                   (when (and (%ssa-value-p operand) (member operand defined)
                              (= (gethash operand uses 0) 1))
                     (setf (gethash operand candidates) t)))))
          (dolist (instruction (%ssa-block-instructions block))
            (consider (%ssa-instruction-operands instruction))
            (when (%ssa-instruction-result instruction)
              (push (%ssa-instruction-result instruction) defined)))
          (consider (%ssa-terminator-operands block function))
          (dolist (value defined)
            (when (and (%ssa-token-p value) (plusp (gethash value uses 0))
                       (not (gethash value candidates)))
              (error "The values token ~A of ~S is not used once, from the top of the stack."
                     (%ssa-value-name value) (%ssa-function-name function)))))))))

(defun %ssa-free-operand-p (operand function)
  "True when OPERAND can be pushed at any point of FUNCTION: a constant, or a
required parameter, read from the arguments."
  (or (not (%ssa-value-p operand))
      (and (member operand (%ssa-function-parameters function)) t)))

(defun %ssa-plan-prepushes (block function stacked)
  "Plans the pre-pushes of BLOCK of FUNCTION with the values STACKED kept on
the stack. Operands are pushed in order, and a value kept on the stack is
there from its definition, so an operand that precedes such a value in an
operand list must be pushed before that value's evaluation starts: at the
first instruction whose pushes are part of it. A constant or a parameter can
be pushed there; another operand cannot, and the value it precedes is then
returned, to be kept off the stack. Returns a hash table from instructions to
the groups of operands pushed before them, in the order of pushing, each
operand as a list (:PRE operand consumer value), where VALUE is the value
kept on the stack whose start it precedes; and the value to keep off the
stack, or NIL."
  (let ((start (make-hash-table :test 'eq))
        (table (make-hash-table :test 'eq)))
    (flet ((stackedp (operand) (and (%ssa-value-p operand) (gethash operand stacked))))
      (flet ((consume (operands consumer)
               (let ((run nil))
                 (dolist (operand operands)
                   (if (stackedp operand)
                       (when run
                         (let ((point (gethash operand start)))
                           (unless (and point (every (lambda (o) (%ssa-free-operand-p o function)) run))
                             (return-from %ssa-plan-prepushes (values table operand)))
                           ;; A later consumer's group is pushed before an earlier one's.
                           (push (mapcar (lambda (o) (list :pre o consumer operand)) (reverse run))
                                 (gethash point table))
                           (setq run nil)))
                       (push operand run))))))
        (dolist (instruction (%ssa-block-instructions block))
          (let ((operands (%ssa-instruction-operands instruction)))
            (consume operands instruction)
            (let ((result (%ssa-instruction-result instruction)))
              (when (and result (stackedp result))
                (let ((first (find-if #'stackedp operands)))
                  (setf (gethash result start) (if first (gethash first start) instruction)))))))
        (consume (%ssa-terminator-operands block function) :terminator)))
    (values table nil)))

(defun %ssa-stack-item-value (item)
  "The value that ITEM of a simulated stack stands for: the value itself, or,
for an operand pushed ahead, the value kept on the stack whose start it
precedes."
  (if (and (consp item) (eq (first item) :pre)) (fourth item) item))

(defun %ssa-simulate-block (block function stacked prepushes)
  "Runs the stack of BLOCK of FUNCTION with the values STACKED kept on it and
the operands PREPUSHES pushed ahead, and returns a value to keep off the stack
when one must be, or NIL. Signals an error when a values token is not on top
of the stack where it is used, or the values area may have been overwritten
since its definition."
  (let ((stack nil)
        (clobbered nil))
    (dolist (phi (%ssa-block-phis block))
      (when (%ssa-token-p (%ssa-phi-result phi)) (push (%ssa-phi-result phi) stack)))
    (flet ((take (operands consumer where)
             ;; The operands up to the last kept on the stack must be on top of
             ;; it in order, those before it pushed ahead; the rest are pushed here.
             (let* ((last (position-if (lambda (o) (and (%ssa-value-p o) (gethash o stacked)))
                                       operands :from-end t))
                    (count (if last (+ last 1) 0))
                    (expected (subseq operands 0 count))
                    (top (reverse (subseq stack 0 (min count (length stack))))))
               (unless (and (= (length top) count)
                            (every (lambda (operand item)
                                     (if (and (%ssa-value-p operand) (gethash operand stacked))
                                         (eq item operand)
                                         (and (consp item) (eq (first item) :pre)
                                              (eq (second item) operand) (eq (third item) consumer))))
                                   expected top))
                 (let ((wrong (find-if (lambda (o) (and (%ssa-value-p o) (gethash o stacked)
                                                        (not (%ssa-token-p o))))
                                       expected)))
                   (if wrong
                       (return-from %ssa-simulate-block wrong)
                       (error "A values token is not on top of the stack at ~A of ~S." where
                              (%ssa-function-name function)))))
               (dolist (operand expected)
                 (when (and (%ssa-token-p operand) (member operand clobbered))
                   (error "The values token ~A may be overwritten before ~A of ~S."
                          (%ssa-value-name operand) where (%ssa-function-name function))))
               (setq stack (nthcdr count stack)))))
      (dolist (instruction (%ssa-block-instructions block))
        (dolist (group (gethash instruction prepushes))
          (dolist (item group) (push item stack)))
        (take (%ssa-instruction-operands instruction) instruction (%ssa-instruction-operator instruction))
        ;; These leave values of their own on the stack, under what follows, so no
        ;; value of the SSA form, nor an operand pushed ahead, may be on the stack
        ;; across them.
        (when (and stack (member (%ssa-instruction-operator instruction) *%ssa-stack-barriers*))
          (let ((wrong (find-if-not #'%ssa-token-p stack)))
            (if wrong
                (return-from %ssa-simulate-block (%ssa-stack-item-value wrong))
                (error "A values token is on the stack across ~A in ~S."
                       (%ssa-instruction-operator instruction) (%ssa-function-name function)))))
        (unless (member (%ssa-instruction-operator instruction) *%ssa-transparent-operators*)
          (setq clobbered (append (remove-if-not #'%ssa-token-p stack) clobbered)))
        (let ((result (%ssa-instruction-result instruction)))
          (when (and result (gethash result stacked)) (push result stack))))
      (take (%ssa-terminator-operands block function) :terminator (car (%ssa-block-terminator block)))
      (when stack
        (error "Values are left on the stack at the end of block ~A of ~S."
               (%ssa-block-label block) (%ssa-function-name function))))
    nil))

(defun %ssa-schedule-stack (function uses)
  "The values of FUNCTION kept on the stack, and the operands pushed ahead of
them: the candidates, less those whose place on the stack does not suit their
use, found by planning and running the stack of each block until none is
wrong. A value kept on the stack is used in its own block, so each block is
settled on its own. A values token must stay on the stack. Returns the values,
as a hash table, and the pre-pushes of every block, as %SSA-PLAN-PREPUSHES
gives them."
  (let ((stacked (%ssa-stack-candidates function uses))
        (prepushes (make-hash-table :test 'eq)))
    (dolist (block (%ssa-function-blocks function))
      (loop
        (multiple-value-bind (table wrong) (%ssa-plan-prepushes block function stacked)
          (let ((wrong (or wrong (%ssa-simulate-block block function stacked table))))
            (unless wrong
              (maphash (lambda (instruction groups) (setf (gethash instruction prepushes) groups)) table)
              (return))
            (when (%ssa-token-p wrong)
              (error "The values token ~A cannot stay on the stack in ~S."
                     (%ssa-value-name wrong) (%ssa-function-name function)))
            (remhash wrong stacked)))))
    (values stacked prepushes)))

;;; Emission

(defstruct (%ssa-emitter (:constructor %make-ssa-emitter (function record uses stacked prepushes)))
  "The state of the generation of bytecode for the SSA function FUNCTION into
the function record RECORD of the current compiler: USES, STACKED and
PREPUSHES, from scheduling; LOCALS, from values to their locals; and LABELS,
from blocks to their labels."
  function
  record
  uses
  stacked
  prepushes
  (locals (make-hash-table :test 'eq))
  (labels (make-hash-table :test 'eq)))

(defun %ssa-local (emitter value)
  "The local of the frame that holds VALUE, allocated on first need."
  (or (gethash value (%ssa-emitter-locals emitter))
      (setf (gethash value (%ssa-emitter-locals emitter))
            (allocate-local (%ssa-emitter-record emitter)))))

(defun %ssa-emit-code (emitter instruction delta)
  "Emits the VLM INSTRUCTION, whose effect on the depth of the stack is DELTA."
  (emit (%ssa-emitter-record emitter) instruction delta))

(defun %ssa-parameter-index (emitter value)
  "The index among the arguments of the required parameter VALUE of the
function being emitted, or NIL when VALUE is not one. A parameter is read from
the arguments at each use instead of being copied into a local: this is the
back end's assignment of storage, which the native back end makes in its own
terms (design-specification, specification/compiler-ir-v0.md, section 4)."
  (position value (%ssa-function-parameters (%ssa-emitter-function emitter))))

(defun %ssa-push (emitter operand)
  "Pushes OPERAND, unless it is a value kept on the stack, which is already
there: a constant; a parameter, read from the arguments; or the local of a
value."
  (let ((index nil))
    (cond ((not (%ssa-value-p operand)) (emit-constant (%ssa-emitter-record emitter) operand))
          ((gethash operand (%ssa-emitter-stacked emitter)) nil)
          ((setq index (%ssa-parameter-index emitter operand))
           (%ssa-emit-code emitter (list 'argument-ref index) 1))
          (t (%ssa-emit-code emitter (list 'local-ref (%ssa-local emitter operand)) 1)))))

(defun %ssa-push-operands (emitter operands)
  "Pushes those of OPERANDS that follow the last value kept on the stack, in
order, as %SSA-PUSH does: those before it are on the stack already, kept
there or pushed ahead of it."
  (let ((last (position-if (lambda (operand)
                             (and (%ssa-value-p operand) (gethash operand (%ssa-emitter-stacked emitter))))
                           operands :from-end t)))
    (dolist (operand (if last (nthcdr (+ last 1) operands) operands))
      (%ssa-push emitter operand))))

(defun %ssa-label (emitter block)
  "The label of BLOCK."
  (or (gethash block (%ssa-emitter-labels emitter))
      (setf (gethash block (%ssa-emitter-labels emitter)) (new-label))))

(defun %ssa-store-result (emitter instruction)
  "Disposes of the value that INSTRUCTION has left on the stack: kept there,
stored in its local, or dropped when it is not used."
  (let ((result (%ssa-instruction-result instruction)))
    (cond ((gethash result (%ssa-emitter-stacked emitter)))
          ((plusp (gethash result (%ssa-emitter-uses emitter) 0))
           (%ssa-emit-code emitter (list 'local-set (%ssa-local emitter result)) -1))
          (t (%ssa-emit-code emitter '(drop) -1)))))

(defun %ssa-emit-instruction (emitter instruction)
  "Emits INSTRUCTION: its operands, then its code; a value it defines is left
on the stack, stored or dropped. The operands pushed ahead of the values kept
on the stack whose evaluation starts here are pushed first."
  (let ((arguments (%ssa-instruction-arguments instruction))
        (record (%ssa-emitter-record emitter)))
    (dolist (group (gethash instruction (%ssa-emitter-prepushes emitter)))
      (dolist (item group) (%ssa-push emitter (second item))))
    (%ssa-push-operands emitter (%ssa-instruction-operands instruction))
    (case (%ssa-instruction-operator instruction)
      ((constant) (emit-constant record (first arguments)))
      ((global-function) (emit-constant record (first arguments)) (%ssa-emit-code emitter '(symbol-function) 0))
      ((special-ref) (emit-constant record (first arguments)) (%ssa-emit-code emitter '(symbol-value) 0))
      ((special-set) (%ssa-emit-code emitter '(set-symbol-value) -1) (%ssa-emit-code emitter '(drop) -1))
      ((bind) (%ssa-emit-code emitter '(bind) -2))
      ((unbind) (%ssa-emit-code emitter '(unbind 1) 0))
      ((make-cell) (%ssa-emit-code emitter '(push-nil) 1) (%ssa-emit-code emitter '(cons) -1))
      ((cell-ref) (%ssa-emit-code emitter '(car) 0))
      ((cell-set) (%ssa-emit-code emitter '(set-car) -1) (%ssa-emit-code emitter '(drop) -1))
      ((closure)
       (let ((count (length (cdr arguments))))
         (emit-constant record (%ssa-compile-function
                                (nth (first arguments) (%ssa-function-nested (%ssa-emitter-function emitter)))))
         (%ssa-push-operands emitter (cdr arguments))
         (%ssa-emit-code emitter (list 'make-closure count) (- count))))
      ((closure-ref) (%ssa-emit-code emitter (list 'closure-ref (first arguments)) 1))
      ((call) (%ssa-emit-code emitter (list 'call (- (length arguments) 2)) (- 2 (length arguments))))
      ((values) (%ssa-emit-code emitter (list 'values (length arguments)) (- 1 (length arguments))))
      ((value-of landing check-arguments) nil)
      ((save-values) (%ssa-emit-code emitter '(push-values) 0))
      ((restore-values) (%ssa-emit-code emitter '(pop-values) 0))
      ((mvc-open)
       ;; The callee stays on the stack; the local of the call counts the values.
       (%ssa-emit-code emitter '(push-fixnum 0) 1)
       (%ssa-emit-code emitter (list 'local-set (%ssa-local emitter (%ssa-instruction-result instruction))) -1))
      ((mvc-push)
       (let ((count (%ssa-local emitter (first arguments))))
         (%ssa-emit-code emitter '(push-values) 0)
         (%ssa-emit-code emitter (list 'local-ref count) 1)
         (%ssa-emit-code emitter '(fixnum-add) -1)
         (%ssa-emit-code emitter (list 'local-set count) -1)))
      ((mvc-call)
       (%ssa-emit-code emitter (list 'local-ref (%ssa-local emitter (first arguments))) 1)
       (%ssa-emit-code emitter '(call-dynamic) -1))
      ((argument) (%ssa-emit-code emitter (list 'argument-ref (first arguments)) 1))
      ((argument-count) (%ssa-emit-code emitter '(argument-count) 1))
      ((rest-list) (%ssa-emit-code emitter (list 'rest-list (first arguments)) 1))
      ((catch-close block-close) (%ssa-emit-code emitter '(frame-close) 0))
      ((cleanup-close) (%ssa-emit-code emitter '(unwind-protect-close) 1))
      (t (let ((entry (assq (%ssa-instruction-operator instruction) *inline-primitives*)))
           (unless entry
             (error "The bytecode back end does not know the instruction ~S."
                    (%ssa-instruction-operator instruction)))
           (generate-primitive-instructions (caddr entry) (length arguments) record))))
    (when (and (%ssa-instruction-result instruction)
               (not (eq (%ssa-instruction-operator instruction) 'mvc-open)))
      (%ssa-store-result emitter instruction))))

(defun %ssa-emit-copies (emitter block successor)
  "Emits the parallel copy of the phi-functions of SUCCESSOR from BLOCK, other
than that of values tokens: the sources pushed in order, then stored into the
locals of the phi-functions in reverse."
  (let ((pairs (remove-if (lambda (pair) (%ssa-token-p (%ssa-phi-result (car pair))))
                          (%ssa-phi-arguments-from block successor))))
    (dolist (pair pairs)
      (%ssa-push emitter (cdr pair)))
    (dolist (pair (reverse pairs))
      (%ssa-emit-code emitter (list 'local-set (%ssa-local emitter (%ssa-phi-result (car pair)))) -1))))

(defun %ssa-emit-jump (emitter target next)
  "Emits a jump to the block TARGET, unless it is NEXT, the block emitted next."
  (unless (eq target next)
    (%ssa-emit-code emitter (list 'jump (%ssa-label emitter target)) 0)))

(defun %ssa-emit-terminator (emitter block next)
  "Emits the copies of the phi-functions of the successors of BLOCK, then its
terminator; NEXT is the block emitted after it."
  (let* ((function (%ssa-emitter-function emitter))
         (terminator (%ssa-block-terminator block))
         (blocks (%ssa-function-blocks function))
         (target (lambda (position) (%ssa-find-block (nth position terminator) blocks))))
    (dolist (successor (%ssa-successor-blocks block function))
      (%ssa-emit-copies emitter block successor))
    (case (car terminator)
      ((jump)
       (%ssa-emit-jump emitter (funcall target 1) next))
      ((branch)
       (%ssa-push emitter (second terminator))
       (%ssa-emit-code emitter (list 'jump-if-nil (%ssa-label emitter (funcall target 3))) -1)
       (%ssa-emit-jump emitter (funcall target 2) next))
      ((return)
       (%ssa-push emitter (second terminator))
       (%ssa-emit-code emitter (if (%ssa-token-p (second terminator)) '(return) '(return-single)) -1))
      ((tail-call)
       (%ssa-push-operands emitter (cddr terminator))
       (let ((count (length (cdddr terminator))))
         (%ssa-emit-code emitter (list 'tail-call count) (- (+ count 1)))))
      ((throw exit-to)
       (let ((tag (second terminator)) (values (third terminator)))
         (if (gethash values (%ssa-emitter-stacked emitter))
             (progn (%ssa-push emitter tag) (%ssa-emit-code emitter '(swap) 0))
             (progn (%ssa-push emitter tag) (%ssa-push emitter values)))
         (%ssa-emit-code emitter '(throw) -2)))
      ((catch-open block-open)
       (%ssa-push emitter (second terminator))
       (%ssa-emit-code emitter (list 'catch-open (%ssa-label emitter (funcall target 3))) -1)
       (%ssa-emit-jump emitter (funcall target 2) next))
      ((cleanup-open)
       (%ssa-emit-code emitter (list 'unwind-protect-open (%ssa-label emitter (funcall target 2))) 0)
       (%ssa-emit-jump emitter (funcall target 1) next))
      ((continue-unwind)
       (%ssa-emit-code emitter '(continue-unwind) -1)
       (%ssa-emit-jump emitter (funcall target 1) next))
      ((unreachable) nil)
      (t (error "The bytecode back end does not know the terminator ~S." (car terminator))))))

(defun %ssa-compile-function (function)
  "The code object of the SSA function FUNCTION, and of the functions nested in
it as its closures make them."
  (%ssa-split-critical-edges function)
  (let ((uses (%ssa-count-uses function)))
    (multiple-value-bind (stacked prepushes) (%ssa-schedule-stack function uses)
      (%ssa-emit-function function uses stacked prepushes))))

(defun %ssa-emit-function (function uses stacked prepushes)
  "The code object of FUNCTION, whose values are used as USES counts and whose
stack is scheduled as STACKED and PREPUSHES give it, and of the functions
nested in it."
  (let* ((record (make-function-record nil (%ssa-function-name function)))
         (emitter (%make-ssa-emitter function record uses stacked prepushes))
         (entry (first (%ssa-function-blocks function)))
         (check (find 'check-arguments (%ssa-block-instructions entry) :key #'%ssa-instruction-operator)))
    (record-set record 5 nil)
    (record-set record 6 nil)
    (record-set record 9 nil)
    ;; Parameters are read from the arguments where they are used, and are
    ;; not copied into locals.
    (do ((blocks (%ssa-function-blocks function) (cdr blocks)))
        ((null blocks))
      (emit-label record (%ssa-label emitter (car blocks)))
      (dolist (instruction (%ssa-block-instructions (car blocks)))
        (%ssa-emit-instruction emitter instruction))
      (%ssa-emit-terminator emitter (car blocks) (cadr blocks)))
    (assemble-code (append (list (cons 'check-arguments (%ssa-instruction-arguments check))
                                 (list 'allocate-locals (record-ref record 7)))
                           (reverse (record-ref record 5)))
                   (record-ref record 6))))

(defun %ssa-compile-lambda (form)
  "Compiles the lambda expression FORM, in the null lexical environment, by
the optimizing compiler: through the SSA form and its optimizations to
bytecode. Returns a function."
  (%make-function (%ssa-compile-function (%ssa-optimize (%ssa-translate-lambda form)))))

;;; The switch, and Core compiled again (compiler-ir-v0, section 1)

(defvar eigenlisp::*optimizing-compiler* t
  "True when COMPILE, COMPILE-FILE and the REPL compile by the optimizing
compiler, through the SSA form; false when they compile by the compiler of the
boot, so that the two can be compared on the same programs.")
(export 'eigenlisp::*optimizing-compiler* :eigenlisp)

(defun %compile-record (function)
  "The code object of the function record FUNCTION, of a function compiled at
top level: by the optimizing compiler when EIGL:*OPTIMIZING-COMPILER* is true,
else by the compiler of the boot."
  (if eigenlisp::*optimizing-compiler*
      (%ssa-compile-function (%ssa-optimize (%ssa-translate-function function)))
      (compile-function-record function)))

(defun %definition-lambda (form)
  "The lambda expression of the top-level DEFUN FORM, as DEFUN makes it."
  (destructuring-bind (name lambda-list &rest body) (cdr form)
    (let ((parsed (%parse-body body t)))
      `(lambda ,lambda-list ,@(first parsed) (block ,name ,@(third parsed))))))

(defun %core-definitions ()
  "The definitions of the boot that still stand: for each name, its last
DEFUN, if the name still has the function that it made, as (name form
function), in the order of the boot."
  (let ((seen (make-hash-table :test 'eq))
        (definitions nil))
    (dolist (definition *%core-definitions* definitions)
      (destructuring-bind (name form function) definition
        (declare (ignore form))
        (unless (gethash name seen)
          (setf (gethash name seen) t)
          (when (and (fboundp name) (eq (symbol-function name) function))
            (push definition definitions)))))))

(defun %recompile-core ()
  "Compiles the functions of the boot again by the optimizing compiler, before
the image is saved, and stops recording definitions. Returns the number of
functions compiled again and the names of those that it could not compile,
which keep the code of the compiler of the boot."
  (setq *%recording-definitions* nil)
  (let ((count 0)
        (failed nil))
    (dolist (definition (%core-definitions))
      (destructuring-bind (name form function) definition
        (declare (ignore function))
        (let ((new (ignore-errors (%ssa-compile-lambda (%definition-lambda form)))))
          (if new
              (progn (setf (symbol-function name) new)
                     (setf (third definition) new)
                     (incf count))
              (push name failed)))))
    (values count (nreverse failed))))

(defun %same-code-p (a b)
  "True when the code objects A and B have the same bytecode and the same
constants, nested code objects compared alike."
  (and (equalp (%code-octets a) (%code-octets b))
       (let ((x (%code-constants a)) (y (%code-constants b)))
         (and (= (length x) (length y))
              (every (lambda (p q)
                       (if (and (%code-p p) (%code-p q)) (%same-code-p p q) (equal p q)))
                     x y)))))

(defun %self-compilation-differences ()
  "The names of the functions of the boot whose code, compiled again by the
optimizing compiler that the boot compiled again, differs from the code that
the boot gave them: none, when the optimizing compiler compiles itself to a
fixed point."
  (let ((different nil))
    (dolist (definition (%core-definitions) (nreverse different))
      (destructuring-bind (name form function) definition
        (unless (%same-code-p (%object-ref (%ssa-compile-lambda (%definition-lambda form)) 0)
                              (%object-ref function 0))
          (push name different))))))
