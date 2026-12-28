;;;; 16-irrational.lisp
;;;; The irrational and transcendental functions (CLHS 12.2): EXP, LOG, EXPT of
;;;; a non-integer power, SQRT of a complex, the trigonometric and hyperbolic
;;;; functions and their inverses, PHASE, CIS and CONJUGATE, and the constant PI.
;;;;
;;;; Copyright (c) 2026 The EigenLisp Contributors. MIT License.
;;;;
;;;; Floats in Core are double floats. Each function of a real reduces its
;;;; argument to a small interval and evaluates a polynomial there. The
;;;; constants of the reductions, PI, PI/2 and LN 2, are computed exactly as
;;;; rationals when this file is loaded, and split into parts whose products by
;;;; small integers are exact (the method of Cody and Waite). The functions of
;;;; a complex follow the definitions and branch cuts of their entries in the
;;;; CLHS.

;;; Constants

;;; The integer nearest X times two to the power BITS, for the rational sum
;;; of a series: ATAN of 1/N by its Taylor series, to BITS bits.
(defun %scaled-atan-inverse (n bits)
  (let* ((scale (ash 1 bits)) (n2 (* n n)) (term (floor scale n)) (sum term) (k 1))
    (loop (setq term (floor term n2))
          (when (zerop term) (return sum))
          (setq sum (if (oddp k) (- sum (floor term (+ (* 2 k) 1))) (+ sum (floor term (+ (* 2 k) 1)))))
          (setq k (+ k 1)))))

(defun %scaled-pi (bits)
  "PI times two to the power BITS, as an integer, by Machin's formula."
  (- (* 16 (%scaled-atan-inverse 5 (+ bits 8))) (* 4 (%scaled-atan-inverse 239 (+ bits 8)))))

(defun %scaled-ln2 (bits)
  "LN 2 times two to the power BITS, as an integer: 2 ATANH 1/3, by its series."
  (let* ((scale (ash 1 (+ bits 8))) (term (floor scale 3)) (sum term) (k 1))
    (loop (setq term (floor term 9))
          (when (zerop term) (return (ash (* 2 sum) -8)))
          (setq sum (+ sum (floor term (+ (* 2 k) 1))))
          (setq k (+ k 1)))))

(defparameter *pi-rational* (/ (ash (%scaled-pi 160) -8) (ash 1 160))
  "PI to 160 bits, as a rational.")
(defparameter *ln2-rational* (/ (%scaled-ln2 160) (ash 1 160))
  "LN 2 to 160 bits, as a rational.")

(defconstant pi (%double *pi-rational*)
  "The double float nearest the ratio of the circumference of a circle to its
diameter.")

;;; The parts of the rational R: a first part of R truncated to multiples of
;;; two to the power -32, which is exact in a double and whose products by
;;; integers below two to the power 20 are exact, and the remainder, as a
;;; double, and the remainder of that.
(defun %cody-waite-parts (r)
  (let* ((first (/ (floor (* r (ash 1 32))) (ash 1 32)))
         (rest (- r first))
         (second (/ (floor (* rest (ash 1 64))) (ash 1 64)))
         (third (- rest second)))
    (list (%double first) (%double second) (%double third))))

(defparameter *half-pi-parts* (%cody-waite-parts (/ *pi-rational* 2)))
(defparameter *ln2-parts* (%cody-waite-parts *ln2-rational*))
(defparameter *half-pi* (%double (/ *pi-rational* 2)))
(defparameter *ln2* (%double *ln2-rational*))

;;; The rational nearer PI to more bits, for the reduction of large arguments,
;;; made when first needed.
(defvar *pi-precise* nil)
(defun %pi-precise ()
  (or *pi-precise*
      (setq *pi-precise* (/ (ash (%scaled-pi 1400) -8) (ash 1 1400)))))

;;; Doubles

(defun %float (number)
  "NUMBER, a real, as a double float."
  (unless (realp number) (error 'type-error :datum number :expected-type 'real))
  (%double number))

(defun %double-finite-p (x)
  (not (%fixnum-equal (%fixnum-logand (%fixnum-shift (%double-high-bits x) -20) 2047) 2047)))

(defun %power-of-two (k)
  "Two to the power K, a double, for K from -1022 to 1023."
  (%double-from-bits (%fixnum-shift (%fixnum-add k 1023) 20) 0))

(defun %scale-double (x k)
  "X times two to the power K."
  (loop (cond ((> k 1023) (setq x (* x (%power-of-two 1023))) (setq k (- k 1023)))
              ((< k -1022) (setq x (* x (%power-of-two -1022))) (setq k (+ k 1022)))
              (t (return (* x (%power-of-two k)))))
        (when (or (zerop x) (not (%double-finite-p x))) (return x))))

;;; The fraction and exponent of the positive finite double X: a double F in
;;; [1/2 SQRT 2, SQRT 2) and an integer E such that X is F times two to the
;;; power E.
(defun %double-fraction-exponent (x)
  (let ((adjust 0))
    (when (%fixnum-equal (%fixnum-logand (%fixnum-shift (%double-high-bits x) -20) 2047) 0)
      ;; A subnormal: scaled into the normal range first.
      (setq x (* x (%power-of-two 54)))
      (setq adjust -54))
    (let* ((high (%double-high-bits x))
           (exponent (- (%fixnum-logand (%fixnum-shift high -20) 2047) 1023))
           (fraction (%double-from-bits (%fixnum-logior (%fixnum-logand high 1048575) 1072693248)
                                        (%double-low-bits x))))
      (if (> fraction 1.4142135623730951d0)
          (values (/ fraction 2) (+ exponent adjust 1))
          (values fraction (+ exponent adjust))))))

(defmacro %with-underflow-masked (&body body)
  "Evaluates BODY with underflow masked: for the series of the functions
below, whose terms may underflow to zero for small arguments where the result
does not (plan decision 2.20)."
  (let ((mask (gensym "MASK")))
    `(let ((,mask (%float-trap-mask)))
       (unwind-protect (progn (%set-float-trap-mask (%fixnum-logior ,mask 2)) ,@body)
         (%set-float-trap-mask ,mask)))))

(defun %polynomial (x coefficients)
  "The polynomial with COEFFICIENTS, from the constant term, at X, by Horner's
rule. Its terms may underflow without the result underflowing."
  (%with-underflow-masked
    (let ((sum (%double 0)))
      (dolist (c (reverse coefficients) sum)
        (setq sum (+ c (* sum x)))))))

(defun %taylor-coefficients (start step count signed)
  "COUNT coefficients 1/K! of a Taylor series, for K from START by STEP,
alternating in sign when SIGNED."
  (let ((result nil) (k start) (sign 1))
    (dotimes (i count (nreverse result))
      (let ((factorial 1))
        (dotimes (j k) (setq factorial (* factorial (+ j 1))))
        (push (%double (/ sign factorial)) result))
      (when signed (setq sign (- sign)))
      (setq k (+ k step)))))

(defparameter *exp-coefficients* (%taylor-coefficients 0 1 16 nil))
(defparameter *sin-coefficients* (%taylor-coefficients 1 2 11 t))
(defparameter *cos-coefficients* (%taylor-coefficients 0 2 11 t))

;;; Exponential and logarithm of doubles

(defun %exp-double (x)
  (cond ((not (%double-finite-p x))
         (if (and (< x 0) (not (/= x x))) (%double 0) x))
        ((> x 709.782712893384d0)
         (%float-exception 1 'floating-point-overflow 'exp (list x) (%double-from-bits 2146435072 0)))
        ((< x -745.1332191019412d0) (%float-exception 2 'floating-point-underflow 'exp (list x) (%double 0)))
        (t (let* ((n (round x *ln2*))
                  (r (- (- (- x (* n (first *ln2-parts*))) (* n (second *ln2-parts*)))
                        (* n (third *ln2-parts*)))))
             (%scale-double (%polynomial r *exp-coefficients*) n)))))

(defun %log-double (x)
  "The logarithm of the positive double X."
  (if (not (%double-finite-p x))
      x
      (multiple-value-bind (fraction exponent) (%double-fraction-exponent x)
        (let* ((s (/ (- fraction 1) (+ fraction 1)))
               (s2 (* s s))
               (sum (%double 0)))
          ;; 2 ATANH S, by its series in S, to the power 25.
          (do ((k 25 (- k 2))) ((< k 1))
            (setq sum (+ (/ (%double 1) k) (* s2 sum))))
          (+ (* exponent (first *ln2-parts*))
             (+ (* 2 s sum) (* exponent (+ (second *ln2-parts*) (third *ln2-parts*)))))))))

(defun %log1p-double (u)
  "The logarithm of 1 + U, accurate for small U (Kahan's method)."
  (let ((w (+ (%double 1) u)))
    (if (= w 1) u (* (%log-double w) (/ u (- w 1))))))

;;; Trigonometric functions of doubles

;;; X reduced by a multiple N of PI/2 to R in [-PI/4, PI/4]; returns R and N
;;; modulo 4.
(defun %reduce-half-pi (x)
  (if (< (abs x) 823549.6654663429d0)
      (let* ((n (round x *half-pi*))
             (r (- (- (- x (* n (first *half-pi-parts*))) (* n (second *half-pi-parts*)))
                   (* n (third *half-pi-parts*)))))
        (values r (mod n 4)))
      ;; Exactly: X is a rational, reduced by a rational nearer PI/2.
      (let* ((exact (rational x))
             (half-pi (/ (%pi-precise) 2))
             (n (round exact half-pi)))
        (values (%double (- exact (* n half-pi))) (mod n 4)))))

(defun %sin-kernel (r) (* r (%polynomial (%with-underflow-masked (* r r)) *sin-coefficients*)))
(defun %cos-kernel (r) (%polynomial (%with-underflow-masked (* r r)) *cos-coefficients*))

(defun %sin-double (x)
  (if (not (%double-finite-p x))
      (error 'floating-point-invalid-operation :operation 'sin :operands (list x))
      (multiple-value-bind (r quadrant) (%reduce-half-pi x)
        (case quadrant
          ((0) (%sin-kernel r)) ((1) (%cos-kernel r)) ((2) (- (%sin-kernel r))) (t (- (%cos-kernel r)))))))

(defun %cos-double (x)
  (if (not (%double-finite-p x))
      (error 'floating-point-invalid-operation :operation 'cos :operands (list x))
      (multiple-value-bind (r quadrant) (%reduce-half-pi x)
        (case quadrant
          ((0) (%cos-kernel r)) ((1) (- (%sin-kernel r))) ((2) (- (%cos-kernel r))) (t (%sin-kernel r))))))

(defparameter *tan-pi-12* (- 2 (sqrt 3))
  "TAN PI/12, 2 - SQRT 3, below which ATAN is evaluated by its series.")
(defparameter *sqrt-3* (sqrt 3))

;;; The arctangent of the double X, by its series near zero, after the
;;; reductions ATAN X = PI/2 - ATAN 1/X and ATAN X = PI/6 + ATAN of
;;; (X SQRT 3 - 1) / (X + SQRT 3).
(defun %atan-double (x)
  (cond ((/= x x) x)
        ((minusp x) (- (%atan-double (- x))))
        ((> x 1) (- *half-pi* (%atan-double (/ (%double 1) x))))
        ((> x *tan-pi-12*)
         (+ (/ pi 6) (%atan-double (/ (- (* x *sqrt-3*) 1) (+ x *sqrt-3*)))))
        (t (let ((sum (%with-underflow-masked
                        (let ((x2 (* x x)) (sum (%double 0)))
                          (do ((k 31 (- k 2))) ((< k 1) sum)
                            (setq sum (+ (/ (if (= (mod k 4) 1) (%double 1) (%double -1)) k) (* x2 sum))))))))
             (* x sum)))))

(defun %atan2-double (y x)
  "The angle of the point (X, Y), in (-PI, PI]."
  (cond ((zerop x)
         (cond ((plusp y) *half-pi*) ((minusp y) (- *half-pi*)) ((minusp (%double-sign x)) (* (%double-sign y) pi))
               (t y)))
        ((plusp x) (%atan-double (/ y x)))
        ((minusp (%double-sign y)) (- (%atan-double (/ y x)) pi))
        (t (+ (%atan-double (/ y x)) pi))))

(defun %double-sign (x)
  "1.0 or -1.0, the sign of the double X, of -0.0 as well."
  (if (%fixnum-equal (%fixnum-logand (%double-high-bits x) 2147483648) 0) (%double 1) (%double -1)))

;;; Complex numbers

(defun %complex-float (z)
  "Z as a complex of doubles, a complex or a real."
  (%make-complex (%float (realpart z)) (%float (imagpart z))))

(defun conjugate (number)
  "The complex conjugate of NUMBER; a real is its own conjugate."
  (cond ((complexp number) (complex (realpart number) (- (imagpart number))))
        ((realp number) number)
        (t (error 'type-error :datum number :expected-type 'number))))

(defun phase (number)
  "The angle of NUMBER in the complex plane, in (-PI, PI]."
  (cond ((complexp number) (%atan2-double (%float (imagpart number)) (%float (realpart number))))
        ((realp number) (if (minusp (%double-sign (%float number))) pi (%double 0)))
        (t (error 'type-error :datum number :expected-type 'number))))

(defun cis (radians)
  "The complex whose real part is COS RADIANS and imaginary part SIN RADIANS."
  (let ((x (%float radians)))
    (%make-complex (%cos-double x) (%sin-double x))))

;;; The principal square root of the complex Z: with T the square root of
;;; (|X| + |Z|) / 2, it is T + Y/2T i when X is not negative, and |Y|/2T + T i
;;; with the sign of Y otherwise.
(defun %complex-sqrt (z)
  (let* ((x (%float (realpart z))) (y (%float (imagpart z))))
    (if (and (zerop x) (zerop y))
        (%make-complex (%double 0) y)
        (let ((root (%double-sqrt (/ (+ (abs x) (%complex-abs (%make-complex x y))) 2))))
          (if (not (minusp x))
              (%make-complex root (/ y (* 2 root)))
              (%make-complex (/ (abs y) (* 2 root)) (* (%double-sign y) root)))))))

;;; The exponential and logarithm

(defun exp (number)
  "E raised to the power NUMBER."
  (if (complexp number)
      (let ((magnitude (%exp-double (%float (realpart number))))
            (angle (%float (imagpart number))))
        (complex (* magnitude (%cos-double angle)) (* magnitude (%sin-double angle))))
      (%exp-double (%float number))))

(defun log (number &optional (base nil base-p))
  "The logarithm of NUMBER in BASE, by default the natural logarithm. A
negative real or a complex has a complex logarithm, whose imaginary part is
its phase."
  (if base-p
      (if (zerop base)
          (* base number)
          (/ (log number) (log base)))
      (cond ((complexp number)
             (complex (%log-double (%complex-abs number)) (phase number)))
            ((zerop number) (error 'division-by-zero :operation 'log :operands (list number)))
            ((minusp number) (complex (%log-double (%float (- number))) pi))
            (t (%log-double (%float number))))))

;;; BASE raised to the power POWER, which is not an integer (EXPT of an integer
;;; power is in 03-numbers.lisp): EXP of POWER LOG BASE, except that a power
;;; of 1/2 is a square root, and a float power with an integer value is a
;;; product.
(defun %expt-general (base power)
  (cond ((zerop base)
         (if (plusp (realpart power))
             (* base power)
             (error 'division-by-zero :operation 'expt :operands (list base power))))
        ((eql power 1/2) (sqrt base))
        ((and (double-float-p power) (< (abs power) 2147483648) (= power (round power)))
         (expt (if (complexp base) (%complex-float base) (%float base)) (round power)))
        ((and (realp base) (realp power) (plusp base))
         (%exp-double (* (%float power) (%log-double (%float base)))))
        (t (exp (* power (log base))))))

;;; Trigonometric functions

(defun sin (radians)
  "The sine of RADIANS."
  (if (complexp radians)
      (let ((x (%float (realpart radians))) (y (%float (imagpart radians))))
        (complex (* (%sin-double x) (cosh y)) (* (%cos-double x) (sinh y))))
      (%sin-double (%float radians))))

(defun cos (radians)
  "The cosine of RADIANS."
  (if (complexp radians)
      (let ((x (%float (realpart radians))) (y (%float (imagpart radians))))
        (complex (* (%cos-double x) (cosh y)) (- (* (%sin-double x) (sinh y)))))
      (%cos-double (%float radians))))

(defun tan (radians)
  "The tangent of RADIANS."
  (/ (sin radians) (cos radians)))

(defun asin (number)
  "The arc sine of NUMBER: a real in [-PI/2, PI/2] for a real in [-1, 1], and
otherwise -I LOG (IZ + SQRT (1 - Z^2))."
  (if (and (realp number) (<= -1 number 1))
      (let ((x (%float number)))
        (%atan2-double x (%double-sqrt (- 1 (%with-underflow-masked (* x x))))))
      (let ((z (%complex-float number)))
        (* (complex 0 -1) (log (+ (* (complex 0 1) z) (sqrt (- 1 (%with-underflow-masked (* z z))))))))))

(defun acos (number)
  "The arc cosine of NUMBER: a real in [0, PI] for a real in [-1, 1], and
otherwise PI/2 - ASIN Z."
  (if (and (realp number) (<= -1 number 1))
      (let ((x (%float number)))
        (%atan2-double (%double-sqrt (- 1 (%with-underflow-masked (* x x)))) x))
      (- *half-pi* (asin number))))

(defun atan (y &optional (x nil x-p))
  "The arc tangent of Y; with X, the angle of the point (X, Y)."
  (cond (x-p (%atan2-double (%float y) (%float x)))
        ((complexp y)
         ;; (LOG (1 + IZ) - LOG (1 - IZ)) / 2I
         (let ((z (%complex-float y)))
           (/ (- (log (+ 1 (* (complex 0 1) z))) (log (- 1 (* (complex 0 1) z)))) (complex 0 2))))
        (t (%atan-double (%float y)))))

;;; Hyperbolic functions

(defparameter *sinh-coefficients* (%taylor-coefficients 1 2 9 nil))

(defun sinh (number)
  "The hyperbolic sine of NUMBER."
  (if (complexp number)
      (let ((x (%float (realpart number))) (y (%float (imagpart number))))
        (complex (* (sinh x) (%cos-double y)) (* (cosh x) (%sin-double y))))
      (let ((x (%float number)))
        (if (< (abs x) 1)
            (* x (%polynomial (%with-underflow-masked (* x x)) *sinh-coefficients*))
            (let ((e (%exp-double (abs x))))
              (* (%double-sign x) (/ (- e (/ (%double 1) e)) 2)))))))

(defun cosh (number)
  "The hyperbolic cosine of NUMBER."
  (if (complexp number)
      (let ((x (%float (realpart number))) (y (%float (imagpart number))))
        (complex (* (cosh x) (%cos-double y)) (* (sinh x) (%sin-double y))))
      (let ((e (%exp-double (abs (%float number)))))
        (/ (+ e (/ (%double 1) e)) 2))))

(defun tanh (number)
  "The hyperbolic tangent of NUMBER."
  (if (complexp number)
      (/ (sinh number) (cosh number))
      (let ((x (%float number)))
        (if (> (abs x) 22)
            (%double-sign x)
            (/ (sinh x) (cosh x))))))

(defun asinh (number)
  "The inverse hyperbolic sine of NUMBER: LOG (Z + SQRT (1 + Z^2))."
  (if (complexp number)
      (let ((z (%complex-float number)))
        (log (+ z (sqrt (+ 1 (%with-underflow-masked (* z z)))))))
      (let* ((x (%float number)) (a (abs x)))
        (* (%double-sign x)
           (if (> a 1.0d8)
               (+ (%log-double a) *ln2*)
               (%log1p-double (+ a (%with-underflow-masked
                                       (let ((a2 (* a a))) (/ a2 (+ 1 (%double-sqrt (+ 1 a2)))))))))))))

(defun acosh (number)
  "The inverse hyperbolic cosine of NUMBER: for a real not below 1,
LOG (X + SQRT (X^2 - 1)); otherwise 2 LOG (SQRT ((Z+1)/2) + SQRT ((Z-1)/2))."
  (if (and (realp number) (>= number 1))
      (let ((x (%float number)))
        (if (> x 1.0d8)
            (+ (%log-double x) *ln2*)
            (%log-double (+ x (%double-sqrt (- (* x x) 1))))))
      (let ((z (%complex-float number)))
        (* 2 (log (+ (sqrt (/ (+ z 1) 2)) (sqrt (/ (- z 1) 2))))))))

(defun atanh (number)
  "The inverse hyperbolic tangent of NUMBER: for a real in (-1, 1),
LOG1P (2X / (1 - X)) / 2; otherwise (LOG (1 + Z) - LOG (1 - Z)) / 2."
  (if (and (realp number) (< -1 number 1))
      (let ((x (%float number)))
        (/ (%log1p-double (/ (* 2 x) (- 1 x))) 2))
      (let ((z (%complex-float number)))
        (when (or (= z 1) (= z -1))
          (error 'division-by-zero :operation 'atanh :operands (list number)))
        (/ (- (log (+ 1 z)) (log (- 1 z))) 2))))
