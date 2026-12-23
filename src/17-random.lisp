;;;; 17-random.lisp
;;;; Random numbers (CLHS 12.2): RANDOM, MAKE-RANDOM-STATE, RANDOM-STATE-P and
;;;; *RANDOM-STATE*.
;;;;
;;;; Copyright (c) 2026 The EigenLisp Contributors. MIT License.
;;;;
;;;; The generator is xoshiro256++ (Blackman and Vigna), with a state of four
;;;; 64-bit words, seeded through SplitMix64 as its authors recommend. It is not
;;;; a cryptographic generator. A random state is a structure of type
;;;; RANDOM-STATE whose slot holds a simple vector of the eight 32-bit halves of
;;;; the words, the high half of each first, so that the arithmetic stays within
;;;; fixnums. A random state prints as #S(RANDOM-STATE :STATE #(w0 w1 w2 w3)),
;;;; with the words as integers, and is read back by #S (CLHS 22.1.3.10).

(defconstant +mask-32+ 4294967295)

;;; Words of 64 bits as two halves

(defun %rotate-64 (high low count)
  "The 64-bit word HIGH:LOW rotated left by COUNT bits, below 64, as two values."
  (when (>= count 32)
    (let ((swap high)) (setq high low low swap))
    (setq count (- count 32)))
  (if (= count 0)
      (values high low)
      (values (logand (logior (ash high count) (ash low (- count 32))) +mask-32+)
              (logand (logior (ash low count) (ash high (- count 32))) +mask-32+))))

(defun %next-64 (state)
  "Advances the xoshiro256++ STATE, a vector of eight halves, the high half of
word I at 2I; returns the next output as its high and low halves."
  (let ((h0 (svref state 0)) (l0 (svref state 1)) (h1 (svref state 2)) (l1 (svref state 3))
        (h2 (svref state 4)) (l2 (svref state 5)) (h3 (svref state 6)) (l3 (svref state 7)))
    ;; The result: ROTL (S0 + S3, 23) + S0.
    (let* ((sum-low (+ l0 l3))
           (sum-high (logand (+ h0 h3 (ash sum-low -32)) +mask-32+)))
      (multiple-value-bind (rotated-high rotated-low)
          (%rotate-64 sum-high (logand sum-low +mask-32+) 23)
        (let* ((result-low (+ rotated-low l0))
               (result-high (logand (+ rotated-high h0 (ash result-low -32)) +mask-32+))
               ;; T = S1 << 17.
               (t-high (logand (logior (ash h1 17) (ash l1 -15)) +mask-32+))
               (t-low (logand (ash l1 17) +mask-32+)))
          (setq h2 (logxor h2 h0) l2 (logxor l2 l0))
          (setq h3 (logxor h3 h1) l3 (logxor l3 l1))
          (setq h1 (logxor h1 h2) l1 (logxor l1 l2))
          (setq h0 (logxor h0 h3) l0 (logxor l0 l3))
          (setq h2 (logxor h2 t-high) l2 (logxor l2 t-low))
          (multiple-value-bind (high low) (%rotate-64 h3 l3 45)
            (setf (svref state 0) h0 (svref state 1) l0 (svref state 2) h1 (svref state 3) l1
                  (svref state 4) h2 (svref state 5) l2 (svref state 6) high (svref state 7) low))
          (values result-high (logand result-low +mask-32+)))))))


;;; Seeding

(defun %logxor-64 (a b)
  "The exclusive or of the 64-bit integers A and B."
  (+ (ash (logxor (ash a -32) (ash b -32)) 32) (logxor (mod a 4294967296) (mod b 4294967296))))

(defun %splitmix-64 (seed count)
  "COUNT successive outputs of SplitMix64 from SEED, a 64-bit integer."
  (let ((modulus (ash 1 64)) (outputs nil))
    (dotimes (i count (nreverse outputs))
      (setq seed (mod (+ seed 11400714819323198485) modulus))
      (let ((z seed))
        (setq z (mod (* (%logxor-64 z (ash z -30)) 13787848793156543929) modulus))
        (setq z (mod (* (%logxor-64 z (ash z -27)) 10723151780598845931) modulus))
        (push (%logxor-64 z (ash z -31)) outputs)))))

(defun %state-from-words (words)
  "A state vector of the four 64-bit integers WORDS, which are not all zero."
  (let ((state (make-array 8)) (i 0))
    (dolist (word words state)
      (setf (svref state i) (ash word -32) (svref state (+ i 1)) (mod word 4294967296))
      (setq i (+ i 2)))))

(defun %words-from-state (state)
  (let ((words nil))
    (dotimes (i 4 (nreverse words))
      (push (+ (ash (svref state (* 2 i)) 32) (svref state (+ (* 2 i) 1))) words))))

(defun %make-random-state-object (state)
  (let ((random-state (%make-structure 'random-state 1)))
    (%structure-set random-state 0 state)
    random-state))

(defun %entropy-words ()
  "Four 64-bit words from the entropy of the operating system."
  (let ((octets (make-array 32 :element-type '(unsigned-byte 8))))
    (let ((count (%os-entropy octets)))
      (unless (eql count 32)
        (error "The entropy of the system could not be read (~D)." count)))
    (let ((words nil))
      (dotimes (w 4 (nreverse words))
        (let ((word 0))
          (dotimes (k 8) (setq word (+ (* word 256) (aref octets (+ (* 8 w) k)))))
          (push word words))))))

;;; Random states

(defun random-state-p (object)
  "Whether OBJECT is a random state."
  (eq (%structure-type object) 'random-state))

(defun make-random-state (&optional state)
  "A new random state: a copy of the current random state for NIL, of STATE
for a random state, and for T one seeded from the entropy of the operating
system."
  (cond ((null state) (make-random-state *random-state*))
        ((eq state t)
         (let ((words (%entropy-words)))
           (when (every #'zerop words) (setq words (%splitmix-64 0 4)))
           (%make-random-state-object (%state-from-words words))))
        ((random-state-p state) (%make-random-state-object (copy-seq (%structure-ref state 0))))
        (t (error 'type-error :datum state :expected-type '(or random-state (member nil t))))))

(defvar *random-state* (%make-random-state-object (%state-from-words (%splitmix-64 0 4)))
  "The current random state. It begins from a fixed seed, so that a fresh Core
gives the same sequence; (MAKE-RANDOM-STATE T) gives a state seeded from the
system.")

(defun %random-state-from-keywords (&key state)
  "The random state of the words STATE, for the reader's #S(RANDOM-STATE ...)."
  (unless (and (vectorp state) (= (length state) 4)
               (every (lambda (w) (and (integerp w) (<= 0 w) (< w (ash 1 64)))) state)
               (notevery #'zerop state))
    (error "Not the state of a random state: ~S" state))
  (%make-random-state-object (%state-from-words (coerce state 'list))))
(setf (get 'random-state '%keyword-constructor) '%random-state-from-keywords)

;;; Random numbers

(defun %random-bits (count state)
  "A random integer of COUNT bits from STATE."
  (let ((result 0) (bits 0))
    (loop (when (>= bits count) (return (ash result (- count bits))))
          (multiple-value-bind (high low) (%next-64 state)
            (setq result (+ (ash result 64) (ash high 32) low))
            (setq bits (+ bits 64))))))

(defparameter *two-to-minus-53* (/ (float 1) (ash 1 53)))

(defun random (limit &optional (random-state *random-state*))
  "A random number below LIMIT, a positive integer or float, of its type; the
choice is uniform (CLHS, RANDOM)."
  (unless (random-state-p random-state)
    (error 'type-error :datum random-state :expected-type 'random-state))
  (let ((state (%structure-ref random-state 0)))
    (cond ((and (integerp limit) (plusp limit))
           (if (<= limit 4294967296)
               ;; One draw of 32 bits, rejecting the excess over a multiple of LIMIT.
               (let ((bound (- 4294967296 (mod 4294967296 limit))))
                 (loop (let ((r (%next-64 state)))
                         (when (< r bound) (return (mod r limit))))))
               (let ((count (integer-length limit)))
                 (loop (let ((r (%random-bits count state)))
                         (when (< r limit) (return r)))))))
          ((and (floatp limit) (plusp limit))
           ;; 53 bits, as a double in [0, 1), scaled; a product that rounds to
           ;; LIMIT is drawn again.
           (loop (multiple-value-bind (high low) (%next-64 state)
                   (let ((x (* (%double (+ (ash high 21) (ash low -11))) *two-to-minus-53* limit)))
                     (when (< x limit) (return x))))))
          (t (error 'type-error :datum limit :expected-type '(or (integer 1) (float (0.0))))))))

;;; Printing

(let ((previous *print-object-hook*))
  (setq *print-object-hook*
        (lambda (object stream)
          (cond ((random-state-p object)
                 (write-string "#S(RANDOM-STATE :STATE " stream)
                 (prin1 (coerce (%words-from-state (%structure-ref object 0)) 'simple-vector) stream)
                 (write-char #\) stream)
                 t)
                (previous (funcall previous object stream))
                (t nil)))))
