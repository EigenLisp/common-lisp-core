;;;; 31-native.lisp
;;;; Native code (design-specification, plan decision 2.22, and VLM draft 0,
;;;; section 5.4): the bytecode of a code object is translated into native code
;;;; by copying the native code of each instruction, which the Metamachine
;;;; encodes with holes, and filling the holes; INSTALL-CODE installs it.
;;;;
;;;; Copyright (c) 2026 The EigenLisp Contributors. MIT License.

(in-package :eigenlisp-system)

(defvar *%native-templates* nil
  "The native code of the instructions of the VLM, as the VLM writes it in
vlm-native.lisp: a list with one entry for each instruction, (opcode length
operands octets holes jumps relocations). OPERANDS names the operands in the
order of the encoding; HOLES is a list of (operand position), where OPERAND is
the name of an operand or \"%position\", the position of the instruction in
its bytecode; JUMPS is a list of (position end) for the displacements to the
native code that the operand OFFSET reaches; RELOCATIONS is a list of (kind
position index end), as INSTALL-CODE applies them.")

(defvar *%native-table* nil
  "A simple vector of the entries of *%NATIVE-TEMPLATES* indexed by opcode, made
on first use.")

(defvar *%native-code* t
  "Whether new code objects are given native code where it can be installed.")

(defparameter +%ending-instructions+ '(halt jump return return-single)
  "The instructions after which control never continues with the next one.")

(defun %native-table ()
  "The native templates indexed by opcode, or NIL when there are none."
  (or *%native-table*
      (and *%native-templates*
           (let ((table (make-array 256 :initial-element nil)))
             (dolist (entry *%native-templates*)
               ;; The native code as an octet vector, for COPY-OCTETS.
               (setf (svref table (first entry))
                     (list* (first entry) (second entry) (third entry)
                            (coerce (fourth entry) '(vector (unsigned-byte 8)))
                            (nthcdr 4 entry))))
             (setq *%native-table* table)))))

(defun %decode-native-operands (octets position instruction names)
  "An alist from the NAMES of the operands of INSTRUCTION, an entry of
*VLM-INSTRUCTIONS*, to their values in the bytecode OCTETS at POSITION."
  (let ((index (+ position 1)))
    (mapcar (lambda (name width)
              (prog1 (cons name (%read-operand octets index (first width) (eq (second width) :signed)))
                (setq index (+ index (floor (first width) 8)))))
            names (cddr instruction))))

(defun %reachable-instructions (octets table)
  "The instructions of the bytecode OCTETS that control reaches from its start,
in order of position: a list of (position entry operands)."
  (let ((seen (make-hash-table)) (work (list 0)) (found '()))
    (loop while work
          do (let ((position (pop work)))
               (unless (or (gethash position seen) (>= position (length octets)))
                 (setf (gethash position seen) t)
                 (let* ((opcode (aref octets position))
                        (entry (or (svref table opcode)
                                   (error "No native code for the opcode ~D." opcode)))
                        (instruction (%instruction-of-opcode opcode))
                        (operands (%decode-native-operands octets position instruction (third entry)))
                        (offset (cdr (assoc "offset" operands :test #'string=)))
                        (next (+ position (second entry))))
                   (push (list position entry operands) found)
                   (when offset (push (+ next offset) work))
                   (unless (member (first instruction) +%ending-instructions+)
                     (push next work))))))
    (sort found #'< :key #'first)))

(defun %store-native-word (octets position value octet-count)
  "Stores VALUE in OCTET-COUNT octets of OCTETS at POSITION, least significant first."
  (dotimes (index octet-count)
    (setf (aref octets (+ position index)) (ldb (byte 8 (* 8 index)) value))))

(defun %translate-to-native (code)
  "The native code of the bytecode of CODE, a vector of octets, and its
relocations, a simple vector of fixnums, four for each, as INSTALL-CODE takes
them."
  (let* ((table (%native-table))
         (octets (%code-octets code))
         (instructions (%reachable-instructions octets table))
         (starts (make-hash-table))
         (size 0))
    (dolist (instruction instructions)
      (setf (gethash (first instruction) starts) size)
      (incf size (length (fourth (second instruction)))))
    (let ((native (make-array size :element-type '(unsigned-byte 8)))
          (relocations '()))
      (dolist (instruction instructions)
        (destructuring-bind (position entry operands) instruction
          (destructuring-bind (opcode length names template holes jumps entry-relocations) entry
            (declare (ignore opcode names))
            (let ((start (gethash position starts)))
              (%copy-octets template 0 native start (length template))
              (dolist (hole holes)
                (%store-native-word native (+ start (second hole))
                                    (if (string= (first hole) "%position")
                                        position
                                        (cdr (assoc (first hole) operands :test #'string=)))
                                    8))
              (dolist (jump jumps)
                (let* ((target (+ position length (cdr (assoc "offset" operands :test #'string=))))
                       (native-target (or (gethash target starts)
                                          (error "The jump at ~D reaches ~D, which is not an instruction."
                                                 position target))))
                  (%store-native-word native (+ start (first jump))
                                      (- native-target (+ start (second jump))) 4)))
              (dolist (relocation entry-relocations)
                (destructuring-bind (kind field index end) relocation
                  (push (list kind (+ start field) index (+ start end)) relocations)))))))
      (values native (coerce (apply #'append (nreverse relocations)) 'simple-vector)))))

(defun %native-hook (code)
  "CODE, a new code object, given native code when *%NATIVE-CODE* is true and the
native code can be installed; its bytecode is kept, and serves when it cannot
(plan decision 2.22, item 5)."
  (when (and *%native-code* (%native-table))
    (multiple-value-bind (native relocations) (%translate-to-native code)
      (%install-code code native relocations nil)))
  code)

(defun %nativize-image ()
  "Gives native code to every live code object that has none, so that an image
saved afterwards keeps it, and returns their number. Code objects whose native
code cannot be made or installed keep running their bytecode."
  (if (null (%native-table))
      0
      (let ((vector (make-array 262144 :initial-element nil))
            (installed 0))
        (%collect-garbage)
        (dotimes (index (%code-objects vector) installed)
          (let ((code (svref vector index)))
            (multiple-value-bind (native relocations) (ignore-errors (%translate-to-native code))
              (when (and native (%install-code code native relocations nil))
                (incf installed))))))))
