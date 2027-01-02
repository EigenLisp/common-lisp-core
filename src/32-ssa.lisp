;;;; 32-ssa.lisp
;;;; The SSA form of the optimizing compiler (design-specification,
;;;; specification/compiler-ir-v0.md, sections 3, 5 and 6): its functions,
;;;; blocks, phi-functions, instructions and terminators; its text form, which
;;;; prints and reads back; and the checker of its invariants.
;;;;
;;;; Copyright (c) 2026 The EigenLisp Contributors. MIT License.
;;;;
;;;; A function has parameters, which are values, and a list of blocks, the
;;;; first its entry. A block has a label, phi-functions, instructions and one
;;;; terminator. A value is defined once: by a parameter, a phi-function or an
;;;; instruction. The text form of a function is
;;;;
;;;;   (function name (%1 ...)
;;;;     (block label ((%2 (phi (label %1) ...)) ...)
;;;;       (%3 (operator argument ...))
;;;;       (operator argument ...)
;;;;       terminator)
;;;;     ...
;;;;     (nested function ...))
;;;;
;;;; in which a value is written %N, an instruction without a result is
;;;; written without one, an argument that is not a value is a constant, and a
;;;; terminator is (jump label), (branch value label label), (return value),
;;;; (tail-call assumptions callee argument ...), (unreachable), (throw tag
;;;; values), (exit-to tag values), (catch-open tag label landing), (block-open
;;;; tag label landing), (cleanup-open label landing) or (continue-unwind
;;;; label). The last form, NESTED, holds the functions nested in this one, if
;;;; any; a CLOSURE instruction names one by its index there.

(in-package :eigenlisp-system)

;;; Structures

(defstruct (%ssa-value (:constructor %make-ssa-value (number &optional definition)))
  "A value of the SSA form: NUMBER, which names it %NUMBER in the text form;
DEFINITION, the parameter list, phi-function or instruction that defines it;
TYPE, its type specifier; and REPRESENTATION, :TAGGED in this first step."
  number
  definition
  (type t)
  (representation :tagged))

(defstruct (%ssa-phi (:constructor %make-ssa-phi (result arguments)))
  "A phi-function: RESULT, the value it defines, and ARGUMENTS, a list of
(block . value), one for each predecessor of its block."
  result
  arguments)

(defstruct (%ssa-instruction (:constructor %make-ssa-instruction (result operator arguments)))
  "An instruction: RESULT, the value it defines, or NIL for an effect;
OPERATOR, a symbol; and ARGUMENTS, values and constants."
  result
  operator
  arguments)

(defstruct (%ssa-block (:constructor %make-ssa-block (label)))
  "A block: LABEL, a symbol; PHIS, its phi-functions; INSTRUCTIONS; TERMINATOR,
a list whose first element is JUMP, BRANCH, RETURN, TAIL-CALL or UNREACHABLE;
and PREDECESSORS, the blocks that end in a transfer to it."
  label
  phis
  instructions
  terminator
  predecessors)

(defstruct (%ssa-function (:constructor %make-ssa-function (name parameters blocks)))
  "A function of the SSA form: NAME; PARAMETERS, values; BLOCKS, the first of
which is its entry; and NESTED, the functions nested in it."
  name
  parameters
  blocks
  nested)

(defparameter *%ssa-terminators*
  '(jump branch return tail-call unreachable throw exit-to catch-open block-open cleanup-open
    continue-unwind)
  "The operators that end a block.")

(defun %ssa-terminator-labels (terminator)
  "The labels of the blocks to which TERMINATOR can transfer control. The
second label of CATCH-OPEN, BLOCK-OPEN and CLEANUP-OPEN is the landing block of
the frame they open."
  (case (car terminator)
    ((jump continue-unwind) (list (second terminator)))
    ((branch catch-open block-open) (list (third terminator) (fourth terminator)))
    ((cleanup-open) (list (second terminator) (third terminator)))
    (t nil)))

(defun %ssa-successors (block blocks)
  "The blocks of BLOCKS to which the terminator of BLOCK transfers control."
  (mapcar (lambda (label) (%ssa-find-block label blocks))
          (%ssa-terminator-labels (%ssa-block-terminator block))))

(defun %ssa-find-block (label blocks)
  "The block of BLOCKS whose label is LABEL; an error when there is none."
  (or (find label blocks :key #'%ssa-block-label)
      (error "The SSA form has no block ~S." label)))

(defun %ssa-compute-predecessors (function)
  "Sets the predecessors of each block of FUNCTION from the terminators of its
blocks, in the order of the blocks; returns FUNCTION."
  (let ((blocks (%ssa-function-blocks function)))
    (dolist (block blocks)
      (setf (%ssa-block-predecessors block) nil))
    (dolist (block blocks)
      (dolist (successor (%ssa-successors block blocks))
        (unless (member block (%ssa-block-predecessors successor))
          (setf (%ssa-block-predecessors successor)
                (append (%ssa-block-predecessors successor) (list block))))))
    function))

;;; The text form

(defun %ssa-value-name (value)
  "The symbol that names VALUE in the text form."
  (intern (format nil "%~D" (%ssa-value-number value)) :eigenlisp-system))

(defun %ssa-print-argument (argument)
  "The text form of ARGUMENT: the name of a value, or a constant quoted when it
could be read as a value or as an operator."
  (cond ((%ssa-value-p argument) (%ssa-value-name argument))
        ((or (consp argument) (and (symbolp argument) (not (keywordp argument))
                                   (not (null argument)) (not (eq argument t))))
         (list 'quote argument))
        (t argument)))

(defun %ssa-print-terminator (terminator)
  "The text form of TERMINATOR."
  (cons (car terminator)
        (mapcar (lambda (part) (if (%ssa-value-p part) (%ssa-value-name part) part))
                (cdr terminator))))

(defun %ssa-print (function)
  "The text form of the SSA function FUNCTION, a list."
  (list* 'function (%ssa-function-name function)
         (mapcar #'%ssa-value-name (%ssa-function-parameters function))
         (append
          (mapcar (lambda (block)
                    (list* 'block (%ssa-block-label block)
                           (mapcar (lambda (phi)
                                     (list (%ssa-value-name (%ssa-phi-result phi))
                                           (cons 'phi (mapcar (lambda (argument)
                                                                (list (%ssa-block-label (car argument))
                                                                      (%ssa-print-argument (cdr argument))))
                                                              (%ssa-phi-arguments phi)))))
                                   (%ssa-block-phis block))
                           (append (mapcar (lambda (instruction)
                                             (let ((form (cons (%ssa-instruction-operator instruction)
                                                               (mapcar #'%ssa-print-argument
                                                                       (%ssa-instruction-arguments instruction)))))
                                               (if (%ssa-instruction-result instruction)
                                                   (list (%ssa-value-name (%ssa-instruction-result instruction)) form)
                                                   form)))
                                           (%ssa-block-instructions block))
                                   (list (%ssa-print-terminator (%ssa-block-terminator block))))))
                  (%ssa-function-blocks function))
          (and (%ssa-function-nested function)
               (list (cons 'nested (mapcar #'%ssa-print (%ssa-function-nested function))))))))

(defun %ssa-value-symbol-p (object)
  "True when OBJECT is a symbol that names a value in the text form: % and
digits."
  (and (symbolp object)
       (let ((name (symbol-name object)))
         (and (> (length name) 1)
              (char= (char name 0) #\%)
              (every #'digit-char-p (subseq name 1))))))

(defun %ssa-read (form)
  "The SSA function whose text form is FORM; its predecessors are computed."
  (destructuring-bind (function-word name parameters &rest forms) form
    (unless (eq function-word 'function)
      (error "~S is not the text form of an SSA function." form))
    (let* ((block-forms (remove 'nested forms :key #'car))
           (nested (cdr (find 'nested forms :key #'car)))
           (values (make-hash-table :test 'eq))
          (blocks (mapcar (lambda (block-form) (%make-ssa-block (second block-form))) block-forms)))
      (labels ((value (symbol)
                 (or (gethash symbol values)
                     (setf (gethash symbol values)
                           (%make-ssa-value (parse-integer (symbol-name symbol) :start 1)))))
               (argument (part)
                 (cond ((%ssa-value-symbol-p part) (value part))
                       ((and (consp part) (eq (car part) 'quote)) (second part))
                       (t part))))
        (let ((function (%make-ssa-function name (mapcar #'value parameters) blocks)))
          (setf (%ssa-function-nested function) (mapcar #'%ssa-read nested))
          (dolist (parameter (%ssa-function-parameters function))
            (setf (%ssa-value-definition parameter) function))
          (loop for block in blocks
                for (nil nil phis . body) in block-forms
                do (setf (%ssa-block-phis block)
                         (mapcar (lambda (phi-form)
                                   (let ((phi (%make-ssa-phi (value (first phi-form))
                                                             (mapcar (lambda (pair)
                                                                       (cons (%ssa-find-block (first pair) blocks)
                                                                             (argument (second pair))))
                                                                     (cdr (second phi-form))))))
                                     (setf (%ssa-value-definition (%ssa-phi-result phi)) phi)
                                     phi))
                                 phis)
                         (%ssa-block-instructions block)
                         (mapcar (lambda (instruction-form)
                                   (let* ((result (and (%ssa-value-symbol-p (first instruction-form))
                                                       (value (first instruction-form))))
                                          (operation (if result (second instruction-form) instruction-form))
                                          (instruction (%make-ssa-instruction result (car operation)
                                                                              (mapcar #'argument (cdr operation)))))
                                     (when result (setf (%ssa-value-definition result) instruction))
                                     instruction))
                                 (butlast body))
                         (%ssa-block-terminator block)
                         (let ((terminator (car (last body))))
                           (cons (car terminator)
                                 (mapcar (lambda (part) (if (%ssa-value-symbol-p part) (value part) part))
                                         (cdr terminator))))))
          (%ssa-compute-predecessors function))))))

;;; Dominators, by the iterative algorithm of K. D. Cooper, T. J. Harvey and
;;; K. Kennedy, "A Simple, Fast Dominance Algorithm", Rice University,
;;; Department of Computer Science, technical report TR-06-33870.

(defun %ssa-reverse-postorder (function)
  "The blocks of FUNCTION reachable from its entry, in reverse postorder."
  (let ((blocks (%ssa-function-blocks function))
        (visited nil)
        (order nil))
    (labels ((visit (block)
               (unless (member block visited)
                 (push block visited)
                 (dolist (successor (%ssa-successors block blocks))
                   (visit successor))
                 (push block order))))
      (visit (first blocks)))
    order))

(defun %ssa-dominators (function)
  "A hash table from each block of FUNCTION reachable from its entry to its
immediate dominator; the entry maps to itself."
  (let* ((order (%ssa-reverse-postorder function))
         (index (make-hash-table :test 'eq))
         (idom (make-hash-table :test 'eq))
         (entry (first order)))
    (loop for block in order for i from 0 do (setf (gethash block index) i))
    (setf (gethash entry idom) entry)
    (labels ((intersect (a b)
               (loop until (eq a b)
                     do (loop while (> (gethash a index) (gethash b index))
                              do (setq a (gethash a idom)))
                        (loop while (> (gethash b index) (gethash a index))
                              do (setq b (gethash b idom))))
               a))
      (loop with changed = t
            while changed
            do (setq changed nil)
               (dolist (block (rest order))
                 (let ((new nil))
                   (dolist (predecessor (%ssa-block-predecessors block))
                     (when (gethash predecessor idom)
                       (setq new (if new (intersect predecessor new) predecessor))))
                   (unless (eq (gethash block idom) new)
                     (setf (gethash block idom) new
                           changed t))))))
    idom))

(defun %ssa-dominates-p (a b idom)
  "True when the block A dominates the block B, by the immediate dominators
IDOM."
  (loop (when (eq a b) (return t))
        (let ((up (gethash b idom)))
          (when (or (null up) (eq up b)) (return nil))
          (setq b up))))

;;; The checker

(defun %ssa-check (function)
  "Checks the invariants of the SSA function FUNCTION (compiler-ir-v0,
section 6): every value is defined once; every use is dominated by its
definition; the phi-functions of a block have one argument for each of its
predecessors; and every block ends with one terminator. Returns a list of the
problems found, each a string, or NIL."
  (let ((problems nil)
        (definitions (make-hash-table :test 'eq))
        (blocks (%ssa-function-blocks function)))
    (flet ((problem (control &rest arguments)
             (push (apply #'format nil control arguments) problems)))
      ;; Definitions: a value of each parameter, phi-function and instruction,
      ;; with the block and the position at which it is defined.
      (flet ((define (value block position)
               (if (gethash value definitions)
                   (problem "~A is defined more than once." (%ssa-value-name value))
                   (setf (gethash value definitions) (cons block position)))))
        (dolist (parameter (%ssa-function-parameters function))
          (define parameter (first blocks) -1))
        (dolist (block blocks)
          (dolist (phi (%ssa-block-phis block))
            (define (%ssa-phi-result phi) block -1))
          (loop for instruction in (%ssa-block-instructions block)
                for position from 0
                when (%ssa-instruction-result instruction)
                  do (define (%ssa-instruction-result instruction) block position))))
      (let ((idom (%ssa-dominators function)))
        (flet ((check-use (value block position where)
                 (let ((definition (gethash value definitions)))
                   (cond ((null definition)
                          (problem "~A, used in ~A, is not defined." (%ssa-value-name value) where))
                         ((null (gethash block idom)))
                         ((eq (car definition) block)
                          (unless (< (cdr definition) position)
                            (problem "~A is used in ~A before its definition." (%ssa-value-name value) where)))
                         ((not (%ssa-dominates-p (car definition) block idom))
                          (problem "The definition of ~A does not dominate its use in ~A."
                                   (%ssa-value-name value) where))))))
          (dolist (block blocks)
            (let ((label (%ssa-block-label block))
                  (predecessors (%ssa-block-predecessors block)))
              (dolist (phi (%ssa-block-phis block))
                (unless (and (= (length (%ssa-phi-arguments phi)) (length predecessors))
                             (every (lambda (predecessor) (assoc predecessor (%ssa-phi-arguments phi)))
                                    predecessors))
                  (problem "The phi-function of ~A in ~A does not have one argument for each predecessor."
                           (%ssa-value-name (%ssa-phi-result phi)) label))
                (dolist (argument (%ssa-phi-arguments phi))
                  (check-use (cdr argument) (car argument)
                             (length (%ssa-block-instructions (car argument)))
                             (format nil "the phi-function of block ~A" label))))
              (loop for instruction in (%ssa-block-instructions block)
                    for position from 0
                    do (when (member (%ssa-instruction-operator instruction) *%ssa-terminators*)
                         (problem "Block ~A has the terminator ~A among its instructions."
                                  label (%ssa-instruction-operator instruction)))
                       (dolist (argument (%ssa-instruction-arguments instruction))
                         (when (%ssa-value-p argument)
                           (check-use argument block position (format nil "block ~A" label)))))
              (let ((terminator (%ssa-block-terminator block)))
                (dolist (target (%ssa-terminator-labels terminator))
                  (unless (find target blocks :key #'%ssa-block-label)
                    (problem "Block ~A transfers to ~A, which is not a block." label target)))
                (if (not (member (car terminator) *%ssa-terminators*))
                    (problem "Block ~A does not end with a terminator." label)
                    (dolist (part (cdr terminator))
                      (when (%ssa-value-p part)
                        (check-use part block (length (%ssa-block-instructions block))
                                   (format nil "the terminator of block ~A" label))))))))))
      (dolist (nested (%ssa-function-nested function))
        (dolist (problem (%ssa-check nested))
          (push (format nil "In ~S: ~A" (%ssa-function-name nested) problem) problems)))
      (nreverse problems))))
