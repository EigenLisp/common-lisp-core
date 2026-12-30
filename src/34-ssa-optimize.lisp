;;;; 34-ssa-optimize.lisp
;;;; The optimizations of the SSA form, which every back end receives (plan,
;;;; phase 3, section 1, item 6; design-specification,
;;;; specification/compiler-ir-v0.md).
;;;;
;;;; Copyright (c) 2026 The EigenLisp Contributors. MIT License.
;;;;
;;;; Each optimization is a pass over an SSA function, run by %SSA-OPTIMIZE
;;;; between the translation and the back end, and each can be turned off by its variable, so
;;;; that its effect is measured on its own (plan, phase 3, section 3).

(in-package :eigenlisp-system)

(defparameter *%ssa-propagate-constants* t
  "True when the uses of a value made by CONSTANT take the constant itself as
their argument, and the CONSTANT instructions are removed.")

(defun %ssa-constant-value-p (part)
  "True when PART is a value made by a CONSTANT instruction."
  (and (%ssa-value-p part)
       (%ssa-instruction-p (%ssa-value-definition part))
       (eq (%ssa-instruction-operator (%ssa-value-definition part)) 'constant)))

(defun %ssa-propagate-constants (function)
  "Replaces each use in FUNCTION of a value made by CONSTANT with the constant,
an argument that is not a value, in phi-functions, instructions and
terminators, then removes the CONSTANT instructions, which are no longer used.
A value made by GLOBAL-FUNCTION is not a constant: it is the function that the
symbol names when the instruction is reached, which a later redefinition does
not change."
  (flet ((rewrite (part)
           (if (%ssa-constant-value-p part)
               (first (%ssa-instruction-arguments (%ssa-value-definition part)))
               part)))
    (dolist (block (%ssa-function-blocks function))
      (dolist (phi (%ssa-block-phis block))
        (dolist (argument (%ssa-phi-arguments phi))
          (setf (cdr argument) (rewrite (cdr argument)))))
      (dolist (instruction (%ssa-block-instructions block))
        (setf (%ssa-instruction-arguments instruction)
              (mapcar #'rewrite (%ssa-instruction-arguments instruction))))
      (setf (%ssa-block-terminator block) (mapcar #'rewrite (%ssa-block-terminator block))))
    (dolist (block (%ssa-function-blocks function))
      (setf (%ssa-block-instructions block)
            (remove 'constant (%ssa-block-instructions block) :key #'%ssa-instruction-operator))))
  function)

(defun %ssa-optimize (function)
  "Runs the optimizations that are turned on over the SSA function FUNCTION and
the functions nested in it, and returns FUNCTION."
  (when *%ssa-propagate-constants*
    (%ssa-propagate-constants function))
  (mapc #'%ssa-optimize (%ssa-function-nested function))
  function)
