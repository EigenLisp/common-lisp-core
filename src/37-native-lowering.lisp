;;;; 37-native-lowering.lisp
;;;; The first stages of the native back end (design-specification,
;;;; specification/native-backend-v0.md, sections 3 and 4): the SSA form of a
;;;; function lowered to machine operations over virtual registers, taken out
;;;; of SSA by copies, and given registers and slots by the simple allocation.
;;;;
;;;; Copyright (c) 2027 The EigenLisp Contributors. MIT License.
;;;;
;;;; An SSA instruction is lowered from the instructions of the VLM that the
;;;; bytecode back end emits for it (section 3.2, item 8): the stack of the
;;;; bytecode is simulated over operands, and each instruction is replaced by
;;;; the lowering of its action, which the VLM's build writes
;;;; (virtual-lisp-machine, WRITE-LOWERED-ACTIONS) and the boot loads, with
;;;; fresh virtual registers and labels. An operand is a virtual register (:V
;;;; n), a constant (:CONSTANT word), or (:ARGUMENT i), a required parameter,
;;;; read from the arguments as the bytecode back end reads it.
;;;;
;;;; The operations that are not lowered from actions are the back end's own:
;;;; (:RETURN operand), which returns one value, and (:CHECK-ARGUMENTS minimum
;;;; maximum), which checks the number of the arguments at the entry; the
;;;; selection of the next step makes them native code. A function that uses
;;;; anything else not yet translated is not lowered, and the reason is given,
;;;; so that it falls back to templates (section 7).
;;;;
;;;; The result names each location: (:REGISTER i), the I-th register of the
;;;; target's convention :ALLOCATABLE, as the maps number them (section 5,
;;;; item 3); (:SLOT i), the I-th slot of the frame of the native code; or
;;;; (:ARGUMENT i).

(in-package :eigenlisp-system)

(defvar *native-lowered-actions*)
(setf (documentation '*native-lowered-actions* 'variable)
      "From the name of each instruction of the VLM, a keyword, to the lowering
of its action, (:POPS count :INPUTS operands :OUTPUTS operands :VIRTUALS count
:OPERATIONS operations), or (:NOT-LOWERED reason). It is set by the file that
the VLM's build writes, which the boot loads with the native templates, and is
unbound when Core is built without native code.")

(defparameter +%native-allocatable-count+ 8
  "The number of allocatable general registers of the target (native back end
draft 0, section 4, item 2): RSI, RDI, R8 to R11, RBX and R15 on x86-64.")

(defparameter +%native-collector-operations+ '(:native-trap :allocate :call)
  "The machine operations at which the collector can run (native back end draft
0, section 5, item 1).")

(defparameter +%native-no-destination-operations+
  '(:branch-zero :jump :label :return :check-arguments :store-offset
    :store-w8 :store-w16 :store-w32 :store-w64)
  "The machine operations whose second element is not a location they set.")

;;; The lowered actions

(defun %native-not-translated (format-control &rest arguments)
  "Ends the lowering of the current function: it is not translated, for the
reason that FORMAT-CONTROL and ARGUMENTS give."
  (throw '%native-not-translated (apply #'format nil format-control arguments)))

(defun %native-action (name)
  "The lowering of the action of the VLM instruction NAME, a symbol; ends the
lowering when there is none or the action is not lowered."
  (let ((lowering (and (boundp '*native-lowered-actions*)
                       (gethash (intern (symbol-name name) :keyword) *native-lowered-actions*))))
    (cond ((null lowering) (%native-not-translated "no lowering of the instruction ~(~A~)" name))
          ((eq (first lowering) :not-lowered)
           (%native-not-translated "the instruction ~(~A~): ~A" name (second lowering)))
          (t lowering))))

(defun %native-immediates (instruction)
  "An alist from the names of the operands of the VLM INSTRUCTION, a list of
its name and operands, to their values, by the names of the native templates."
  (let ((operands (cdr instruction)))
    (when operands
      (let* ((opcode (second (instruction-entry (car instruction))))
             (table (%native-table))
             (entry (and table (svref table opcode))))
        (unless entry
          (%native-not-translated "no names of the operands of ~(~A~)" (car instruction)))
        (mapcar #'cons (third entry) operands)))))

;;; The state of a lowering

(defstruct (%native-lowering (:constructor %make-native-lowering (function)))
  "The state of the lowering of the SSA function FUNCTION: the number of
virtual registers and of labels made; VALUES, from SSA values to their
operands; LABELS, from blocks to their labels; OPERATIONS, of the block being
lowered, last first; UNIT, the number of the current unit, an SSA instruction,
a terminator or the copies of an edge, whose operations the simple allocation
treats together; UNITS, from the operations to their units; and
SINGLE-TOKENS, the values tokens that stand for exactly one value, which are
lowered as that value."
  function
  (virtuals 0)
  (labels 0)
  (values (make-hash-table :test 'eq))
  (block-labels (make-hash-table :test 'eq))
  (operations nil)
  (single-tokens (make-hash-table :test 'eq))
  (unit 0)
  (units (make-hash-table :test 'eq)))

(defun %native-virtual (lowering)
  "A new virtual register of LOWERING."
  (list :v (incf (%native-lowering-virtuals lowering))))

(defun %native-new-label (lowering)
  "A new label of LOWERING."
  (list :label (incf (%native-lowering-labels lowering))))

(defun %native-block-label (lowering block)
  "The label of BLOCK in LOWERING."
  (or (gethash block (%native-lowering-block-labels lowering))
      (setf (gethash block (%native-lowering-block-labels lowering)) (%native-new-label lowering))))

(defun %native-emit (lowering operation)
  "Appends OPERATION to the current block of LOWERING, in its current unit."
  (setf (gethash operation (%native-lowering-units lowering)) (%native-lowering-unit lowering))
  (push operation (%native-lowering-operations lowering)))

(defun %native-next-unit (lowering)
  "Starts a new unit of LOWERING."
  (incf (%native-lowering-unit lowering)))

;;; Composition of the lowered actions

(defun %native-substitute (form map immediates)
  "FORM, an operation of a lowered action or a part of one, with its virtual
registers and labels replaced as MAP gives them and its immediate operands by
their values in IMMEDIATES."
  (cond ((atom form) form)
        ((and (eq (first form) :v) (integerp (second form)) (null (cddr form)))
         (or (gethash (second form) (car map))
             (error "The virtual register ~S of a lowered action is not mapped." form)))
        ((and (eq (first form) :label) (integerp (second form)) (null (cddr form)))
         (gethash (second form) (cdr map)))
        ((and (eq (first form) :immediate) (stringp (second form)))
         (let ((entry (assoc (second form) immediates :test #'string-equal)))
           (unless entry
             (%native-not-translated "no operand ~A of a lowered action" (second form)))
           (list :constant (cdr entry))))
        (t (mapcar (lambda (part) (%native-substitute part map immediates)) form))))

(defun %native-compose (lowering instructions stack)
  "Emits in LOWERING the lowering of the VLM INSTRUCTIONS, run in order on
STACK, a list of operands with its top first, and returns the stack after
them."
  (dolist (instruction instructions stack)
    (destructuring-bind (&key pops inputs outputs virtuals operations) (%native-action (car instruction))
      (declare (ignore virtuals))
      (let ((map (cons (make-hash-table) (make-hash-table)))
            (immediates (%native-immediates instruction)))
        (when (< (length stack) (length inputs))
          (error "The lowering of ~S reads more of the stack than there is." instruction))
        ;; An input is the operand at its depth; every other virtual register is fresh.
        (loop for input in inputs
              for depth from 0
              do (setf (gethash (second input) (car map)) (nth depth stack)))
        (labels ((walk (form)
                   (when (consp form)
                     (cond ((and (eq (first form) :v) (integerp (second form)))
                            (unless (gethash (second form) (car map))
                              (setf (gethash (second form) (car map)) (%native-virtual lowering))))
                           ((and (eq (first form) :label) (integerp (second form)))
                            (unless (gethash (second form) (cdr map))
                              (setf (gethash (second form) (cdr map)) (%native-new-label lowering))))
                           (t (mapc #'walk form))))))
          (mapc #'walk operations)
          (mapc #'walk outputs))
        (dolist (operation operations)
          (%native-emit lowering (%native-substitute operation map immediates)))
        (setq stack (append (reverse (mapcar (lambda (output) (%native-substitute output map immediates))
                                             outputs))
                            (nthcdr pops stack)))))))

(defun %native-constant-instructions (object)
  "The VLM instructions that push the constant OBJECT, as the bytecode back end
emits them; ends the lowering for a constant that is in the constants of the
code object, which this step does not read."
  (let ((record (make-function-record nil nil)))
    (emit-constant record object)
    (let ((instructions (record-ref record 5)))
      (when (eq (car (first instructions)) 'push-constant)
        (%native-not-translated "a constant of the code object, ~S" object))
      (reverse instructions))))

(defun %native-operand (lowering argument)
  "The operand of the SSA ARGUMENT: the operand of its value, or, for a
constant, a new virtual register that the lowering of its push sets."
  (if (%ssa-value-p argument)
      (or (gethash argument (%native-lowering-values lowering))
          (error "The value %~D is used before it is defined." (%ssa-value-number argument)))
      (first (%native-compose lowering (%native-constant-instructions argument) nil))))

(defun %native-value-operand (lowering value)
  "The operand that holds VALUE, a virtual register made on first need."
  (when (and (%ssa-token-p value) (not (gethash value (%native-lowering-single-tokens lowering))))
    (%native-not-translated "a values token of other than one value"))
  (or (gethash value (%native-lowering-values lowering))
      (setf (gethash value (%native-lowering-values lowering)) (%native-virtual lowering))))

(defun %native-set-result (lowering value operand)
  "Emits the copy of OPERAND into the operand of VALUE."
  (%native-emit lowering (list :move (%native-value-operand lowering value) operand)))

(defun %native-primitive-instructions (operator count)
  "The VLM instructions that the bytecode back end emits for the inline
primitive OPERATOR of COUNT arguments, or NIL when it is not one."
  (let ((entry (assq operator *inline-primitives*)))
    (when entry
      (let ((record (make-function-record nil nil)))
        (generate-primitive-instructions (caddr entry) count record)
        (reverse (record-ref record 5))))))

(defun %native-lower-instruction (lowering instruction)
  "Emits the lowering of the SSA INSTRUCTION in LOWERING."
  (%native-next-unit lowering)
  (let ((operator (%ssa-instruction-operator instruction))
        (arguments (%ssa-instruction-arguments instruction))
        (result (%ssa-instruction-result instruction)))
    (case operator
      ((constant) (%native-set-result lowering result (%native-operand lowering (first arguments))))
      ;; Its result is the argument itself, set before the lowering.
      ((argument))
      ;; A token of one value is that value, and its primary value too.
      ((values value-of)
       (unless (and (= (length arguments) 1)
                    (or (eq operator 'value-of)
                        (gethash result (%native-lowering-single-tokens lowering))))
         (%native-not-translated "multiple values"))
       (%native-set-result lowering result (%native-operand lowering (first arguments))))
      ((check-arguments) (%native-emit lowering (cons :check-arguments arguments)))
      (t (let ((instructions (%native-primitive-instructions operator (length arguments))))
           (unless instructions
             (%native-not-translated "the operator ~(~A~)" operator))
           (let* ((operands (mapcar (lambda (argument) (%native-operand lowering argument)) arguments))
                  (stack (%native-compose lowering instructions (reverse operands))))
             (cond ((and result (= (length stack) 1)) (%native-set-result lowering result (first stack)))
                   ((and (null result) (<= (length stack) 1)))
                   (t (error "The lowering of ~S leaves ~D operands." operator (length stack))))))))))

;;; Out of SSA

(defun %native-sequence-copies (lowering copies)
  "Emits the parallel copy COPIES, a list of (destination . source), as
sequential moves: a move is emitted once its destination is no source of a
copy still to be made, and a cycle is broken by moving one source to a
temporary (native back end draft 0, section 3, item 3)."
  (let ((pending (remove-if (lambda (copy) (equal (car copy) (cdr copy))) copies)))
    (loop while pending
          do (let ((ready (find-if (lambda (copy)
                                     (notany (lambda (other) (equal (cdr other) (car copy))) pending))
                                   pending)))
               (if ready
                   (progn (%native-emit lowering (list :move (car ready) (cdr ready)))
                          (setq pending (remove ready pending :test #'eq)))
                   (let* ((copy (first pending))
                          (temporary (%native-virtual lowering)))
                     (%native-emit lowering (list :move temporary (cdr copy)))
                     (setq pending (mapcar (lambda (other)
                                             (if (equal (cdr other) (cdr copy))
                                                 (cons (car other) temporary)
                                                 other))
                                           pending))))))))

(defun %native-edge-copies (lowering block successor)
  "Emits the copies of the phi-functions of SUCCESSOR from BLOCK, as one unit."
  (let ((pairs (%ssa-phi-arguments-from block successor)))
    (when pairs
      (%native-next-unit lowering)
      ;; The constants are set before the copies, into temporaries of their own.
      (let ((copies (mapcar (lambda (pair)
                              (cons (%native-value-operand lowering (%ssa-phi-result (car pair)))
                                    (%native-operand lowering (cdr pair))))
                            pairs)))
        (%native-sequence-copies lowering copies)))))

(defun %native-lower-terminator (lowering block)
  "Emits the copies of the phi-functions of the successors of BLOCK, then its
terminator."
  (let* ((function (%native-lowering-function lowering))
         (terminator (%ssa-block-terminator block))
         (blocks (%ssa-function-blocks function))
         (target (lambda (position)
                   (%native-block-label lowering (%ssa-find-block (nth position terminator) blocks)))))
    (dolist (successor (%ssa-successor-blocks block function))
      (%native-edge-copies lowering block successor))
    (%native-next-unit lowering)
    (case (car terminator)
      ((jump) (%native-emit lowering (list :jump (funcall target 1))))
      ((branch)
       ;; To the second target when the value is NIL, as JUMP-IF-NIL does.
       (let ((value (%native-operand lowering (second terminator)))
             (nil-operand (first (%native-compose lowering '((push-nil)) nil)))
             (test (%native-virtual lowering)))
         (%native-emit lowering (list :eq test value nil-operand))
         (%native-emit lowering (list :branch-zero test (funcall target 2)))
         (%native-emit lowering (list :jump (funcall target 3)))))
      ((return)
       (when (and (%ssa-token-p (second terminator))
                  (not (gethash (second terminator) (%native-lowering-single-tokens lowering))))
         (%native-not-translated "a return of other than one value"))
       (%native-emit lowering (list :return (%native-operand lowering (second terminator)))))
      ((unreachable))
      (t (%native-not-translated "the terminator ~(~A~)" (car terminator))))))

;;; The simple allocation

(defun %native-virtual-p (operand)
  "True when OPERAND is a virtual register."
  (and (consp operand) (eq (first operand) :v)))

(defun %native-occurrences (blocks)
  "A hash table from each virtual register of BLOCKS, a list of (label
operations), to its occurrences, (index block-index) for each operation that
names it, in order; INDEX counts the operations of all the blocks."
  (let ((occurrences (make-hash-table :test 'equal))
        (index 0))
    (loop for block in blocks
          for block-index from 0
          do (dolist (operation (second block))
               (labels ((walk (form)
                          (when (consp form)
                            (if (%native-virtual-p form)
                                (push (list index block-index) (gethash form occurrences))
                                (mapc #'walk form)))))
                 (mapc #'walk (cdr operation)))
               (incf index)))
    (maphash (lambda (key value) (setf (gethash key occurrences) (nreverse value))) occurrences)
    occurrences))

(defun %native-allocate (blocks units)
  "The locations of the virtual registers of BLOCKS, a list of (label
operations) whose operations UNITS maps to their units, by the simple
allocation (native back end draft 0, section 4, item 5): a hash table from
each virtual register to its location, and the number of slots. A virtual
register is given a register when all its occurrences are in one unit, or in a
unit and the next of the same block with no collector point between them, and
a register is free for the whole of its life; every other is given a slot of
its own, never shared, which keeps its value reachable at least until its last
use, as the compiler plan's decision on reachability requires."
  (let* ((operations (coerce (loop for block in blocks append (second block)) 'simple-vector))
         (occurrences (%native-occurrences blocks))
         (locations (make-hash-table :test 'equal))
         (candidates '())
         (slots 0))
    (flet ((unit (index) (gethash (svref operations index) units))
           (collector-between-p (start end)
             (loop for index from (+ start 1) below end
                   thereis (member (first (svref operations index)) +%native-collector-operations+))))
      (maphash (lambda (virtual found)
                 (let* ((first (first found))
                        (last (car (last found)))
                        (first-unit (unit (first first)))
                        (last-unit (unit (first last))))
                   (if (or (= first-unit last-unit)
                           (and (= last-unit (+ first-unit 1))
                                (= (second first) (second last))
                                (let ((end (position first-unit found :key (lambda (o) (unit (first o)))
                                                                      :from-end t))
                                      (start (position last-unit found :key (lambda (o) (unit (first o))))))
                                  (not (collector-between-p (first (nth end found))
                                                            (first (nth start found)))))))
                       (push (list virtual (first first) (first last)) candidates)
                       (setf (gethash virtual locations) (list :slot (- (incf slots) 1))))))
               occurrences))
    ;; The candidates by the start of their lives, each given a register free
    ;; for the whole of it, or a slot when none is.
    (let ((free-at (make-array +%native-allocatable-count+ :initial-element -1)))
      (dolist (candidate (sort candidates #'< :key #'second))
        (destructuring-bind (virtual start end) candidate
          (let ((register (position-if (lambda (until) (< until start)) free-at)))
            (if register
                (setf (aref free-at register) end
                      (gethash virtual locations) (list :register register))
                (setf (gethash virtual locations) (list :slot (- (incf slots) 1))))))))
    (values locations slots)))

(defun %native-locate (form locations)
  "FORM with its virtual registers replaced by their LOCATIONS."
  (cond ((atom form) form)
        ((%native-virtual-p form) (gethash form locations))
        (t (mapcar (lambda (part) (%native-locate part locations)) form))))

;;; The lowering of a function

(defun %native-find-single-tokens (lowering)
  "Records in LOWERING the values tokens of its function that stand for exactly
one value: those that VALUES of one argument defines, and those of the
phi-functions all of whose arguments are such tokens, to a fixed point."
  (let ((single (%native-lowering-single-tokens lowering))
        (blocks (%ssa-function-blocks (%native-lowering-function lowering)))
        (changed t))
    (dolist (block blocks)
      (dolist (instruction (%ssa-block-instructions block))
        (when (and (eq (%ssa-instruction-operator instruction) 'values)
                   (= (length (%ssa-instruction-arguments instruction)) 1)
                   (%ssa-instruction-result instruction))
          (setf (gethash (%ssa-instruction-result instruction) single) t))))
    (loop while changed
          do (setq changed nil)
             (dolist (block blocks)
               (dolist (phi (%ssa-block-phis block))
                 (let ((result (%ssa-phi-result phi)))
                   (when (and (%ssa-token-p result) (not (gethash result single))
                              (every (lambda (argument) (gethash (cdr argument) single))
                                     (%ssa-phi-arguments phi)))
                     (setf (gethash result single) t changed t))))))))

(defstruct (%native-function (:constructor %make-native-function (name blocks slots)))
  "The SSA function named NAME lowered to machine operations over locations:
BLOCKS, a list of (label operations) in the order of the SSA form, the first
its entry; and SLOTS, the number of slots of its frame."
  name
  blocks
  slots)

(defun %native-lower (function)
  "The SSA function FUNCTION lowered to machine operations, taken out of SSA
and allocated, as a %NATIVE-FUNCTION; or NIL and the reason, a string, when it
uses what the back end does not yet translate. Splits its critical edges as the
bytecode back end does."
  (%ssa-split-critical-edges function)
  (let ((lowering (%make-native-lowering function))
        (blocks '()))
    (let ((reason
            (catch '%native-not-translated
              (when (%ssa-function-nested function)
                (%native-not-translated "nested functions"))
              (loop for parameter in (%ssa-function-parameters function)
                    for index from 0
                    do (setf (gethash parameter (%native-lowering-values lowering)) (list :argument index)))
              (%native-find-single-tokens lowering)
              ;; Every value has its operand before any is used, whatever the
              ;; order of the blocks.
              (dolist (block (%ssa-function-blocks function))
                (dolist (phi (%ssa-block-phis block))
                  (%native-value-operand lowering (%ssa-phi-result phi)))
                (dolist (instruction (%ssa-block-instructions block))
                  (let ((result (%ssa-instruction-result instruction)))
                    (when result
                      (if (eq (%ssa-instruction-operator instruction) 'argument)
                          (setf (gethash result (%native-lowering-values lowering))
                                (list :argument (first (%ssa-instruction-arguments instruction))))
                          (%native-value-operand lowering result))))))
              (dolist (block (%ssa-function-blocks function))
                (setf (%native-lowering-operations lowering) nil)
                (%native-emit lowering (list :label (%native-block-label lowering block)))
                (dolist (instruction (%ssa-block-instructions block))
                  (%native-lower-instruction lowering instruction))
                (%native-lower-terminator lowering block)
                (push (list (%native-block-label lowering block)
                            (reverse (%native-lowering-operations lowering)))
                      blocks))
              nil)))
      (if reason
          (values nil reason)
          (let ((blocks (nreverse blocks)))
            (multiple-value-bind (locations slots) (%native-allocate blocks (%native-lowering-units lowering))
              (%make-native-function
               (%ssa-function-name function)
               (mapcar (lambda (block) (list (first block) (%native-locate (second block) locations)))
                       blocks)
               slots)))))))
