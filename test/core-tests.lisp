;;;; core-tests.lisp
;;;; Tests of EigenLisp Core, compiled after Core is loaded.
;;;;
;;;; Copyright (c) 2026 The EigenLisp Contributors. MIT License.

(defvar *tests* 0)
(defvar *failures* 0)

(defun check (name expected actual)
  "Counts a test, and reports it when ACTUAL is not EQUAL to EXPECTED."
  (setq *tests* (+ *tests* 1))
  (unless (equal expected actual)
    (setq *failures* (+ *failures* 1))
    (%write-string 1 "FAIL ")
    (%write-object 1 name)
    (%write-string 1 " expected ")
    (%write-object 1 expected)
    (%write-string 1 " got ")
    (%write-object 1 actual)
    (%newline 1)))

;;; Macros and destructuring
(defmacro test-swap ((a b) &key (order :normal)) (if (eq order :normal) `(list ,b ,a) `(list ,a ,b)))
(check 'destructuring-macro '(2 1) (test-swap (1 2)))
(check 'destructuring-key '(1 2) (test-swap (1 2) :order :reverse))
(defmacro test-whole (&whole form &rest arguments) (list 'quote (list (car form) (length arguments))))
(check 'whole '(test-whole 3) (test-whole a b c))
(check 'destructuring-bind '(1 2 3 (4 5)) (destructuring-bind (a (b c) &rest d) '(1 (2 3) 4 5) (list a b c d)))
(check 'destructuring-optional '(1 9 nil) (destructuring-bind (a &optional (b 9 b-p)) '(1) (list a b b-p)))
(check 'destructuring-dotted '(1 (2 3)) (destructuring-bind (a . b) '(1 2 3) (list a b)))

;;; Functions
(defun test-block (x) (when (> x 2) (return-from test-block :big)) :small)
(check 'defun-block :big (test-block 3))
(defun (setf test-place) (value cons) (setf (car cons) (* 2 value)))
(check 'setf-function '(10 . 2) (let ((c (cons 1 2))) (setf (test-place c) 5) c))

;;; Variables
(defvar *test-var* 1)
(defvar *test-var* 2)
(check 'defvar 1 *test-var*)
(defparameter *test-parameter* 3)
(defun test-special () *test-parameter*)
(check 'special-binding 4 (let ((*test-parameter* 4)) (test-special)))
(check 'special-restored 3 (test-special))

;;; Control
(check 'dolist '(3 2 1) (let ((r nil)) (dolist (x '(1 2 3)) (push x r)) r))
(check 'dolist-return 2 (dolist (x '(1 2 3)) (when (= x 2) (return x))))
(check 'dotimes 10 (let ((s 0)) (dotimes (i 5 s) (setq s (+ s i)))))
(check 'do '(4 5) (do ((i 0 (+ i 1)) (j 3 (- j 1))) ((= i 4) (list i (+ j 6)))))
(check 'do* 8 (do* ((i 1 (* i 2)) (j i i)) ((> i 5) j)))
(check 'loop 5 (let ((i 0)) (loop (when (= i 5) (return i)) (setq i (+ i 1)))))
(check 'prog1 1 (let ((a 1)) (prog1 a (setq a 2))))
(check 'psetq '(2 1) (let ((a 1) (b 2)) (psetq a b b a) (list a b)))
(check 'ecase :two (ecase 2 (1 :one) (2 :two)))

;;; Values
(check 'multiple-value-bind '(1 2 nil) (multiple-value-bind (a b c) (values 1 2) (list a b c)))
(check 'values-list '(1 2 3) (multiple-value-list (values-list '(1 2 3))))
(check 'multiple-value-setq '(3 4) (let ((a 0) (b 0)) (multiple-value-setq (a b) (values 3 4)) (list a b)))
(check 'nth-value 2 (nth-value 1 (values 1 2 3)))

;;; Places
(check 'setf-car '(9 2) (let ((l (list 1 2))) (setf (car l) 9) l))
(check 'setf-nth '(1 2 7) (let ((l (list 1 2 3))) (setf (nth 2 l) 7) l))
(check 'incf 6 (let ((a 5)) (incf a) a))
(check 'incf-place '(3 2) (let ((l (list 1 2))) (incf (car l) 2) l))
(check 'push-pop '(1 (2)) (let ((l (list 2))) (push 1 l) (list (pop l) l)))
(check 'pushnew '(1 2) (let ((l (list 1 2))) (pushnew 1 l) l))
(check 'setf-get 5 (progn (setf (get 'test-symbol 'p) 4) (setf (get 'test-symbol 'p) 5) (get 'test-symbol 'p)))
(check 'setf-multiple 3 (let ((a 1) (b 2)) (setf a 2 b 3) b))

;;; Numbers
(check 'add-variadic 10 (+ 1 2 3 4))
(check 'add-none 0 (+))
(check 'mul-none 1 (*))
(check 'negate -5 (- 5))
(check 'divide-exact 3 (/ 12 4))
(check 'bignum-boundary '(4 6 1 1 6 8 6 0 1 8 4 2 7 3 8 7 9 0 4) (%decimal-digits (+ most-positive-fixnum 1)))
(check 'bignum-back t (eql most-positive-fixnum (- (+ most-positive-fixnum 1) 1)))
(check 'bignum-fixnump t (fixnump (- (+ most-positive-fixnum 1) 1)))
(check 'expt-2-100 '(1 2 6 7 6 5 0 6 0 0 2 2 8 2 2 9 4 0 1 4 9 6 7 0 3 2 0 5 3 7 6) (%decimal-digits (expt 2 100)))
(check 'factorial-25 '(1 5 5 1 1 2 1 0 0 4 3 3 3 0 9 8 5 9 8 4 0 0 0 0 0 0)
       (%decimal-digits (let ((r 1)) (dotimes (i 25 r) (setq r (* r (+ i 1)))))))
(check 'bignum-cancel 0 (- (expt 2 100) (expt 2 100)))
(check 'bignum-negative '(- -1) (list (if (minusp (- (expt 2 100))) '- '+) (signum (- (expt 3 50)))))
(check 'most-negative t (fixnump (- most-negative-fixnum 0)))
(check 'most-negative-negate t (bignump (- most-negative-fixnum)))
(check 'bignum-truncate 1000000000000000000 (truncate (expt 10 30) (expt 10 12)))
(check 'bignum-remainder 7 (rem (+ (expt 10 30) 7) (expt 10 12)))
(check 'bignum-compare t (< (expt 2 100) (expt 2 101)))
(check 'bignum-eql t (eql (expt 2 100) (* (expt 2 50) (expt 2 50))))
(check 'floor '(-4 1) (multiple-value-list (floor -7 2)))
(check 'ceiling '(4 -1) (multiple-value-list (ceiling 7 2)))
(check 'round-even '(2 1) (multiple-value-list (round 5 2)))
(check 'round-odd '(4 -1) (multiple-value-list (round 7 2)))
(check 'mod 2 (mod -7 3))
(check 'rem -1 (rem -7 3))
(check 'ash '(-1 4 -3 t) (list (ash -1 -5) (ash (expt 2 100) -98) (ash -5 -1) (= (ash 1 100) (expt 2 100))))
(check 'max-min '(5 1) (list (max 1 5 3) (min 4 1 3)))
(check 'gcd 6 (gcd 12 18))
(check 'isqrt t (= (isqrt (expt 10 40)) (expt 10 20)))
(check 'comparisons '(t nil t t) (list (< 1 2 3) (< 1 3 2) (>= 3 3 1) (/= 1 2 3)))
(check 'double-equal t (= (float 1) 1))
(check 'double-truncate '(3 t) (multiple-value-bind (q r) (truncate (/ (float 7) 2)) (list q (= r (/ (float 1) 2)))))
(check 'double-sqrt t (= (sqrt 16) 4))
(check 'double-exact t (= (truncate (float (expt 2 70))) (expt 2 70)))
(check 'double-bignum t (= (float (expt 2 70)) (expt 2 70)))
(check 'double-mixed t (< 1 (/ (float 3) 2) 2))

(%write-string 1 "core tests: ")
(%write-fixnum 1 *tests*)
(%write-string 1 " run, ")
(%write-fixnum 1 *failures*)
(%write-string 1 " failed")
(%newline 1)
(%halt (if (= *failures* 0) 0 1))
:end-of-source
