;;;; 03-numbers.lisp
;;;; Numbers: fixnums, bignums, ratios, double floats and complex numbers, and
;;;; generic arithmetic.
;;;;
;;;; Copyright (c) 2026 The EigenLisp Contributors. MIT License.
;;;;
;;;; An integer is a fixnum when it is in the range of fixnums, and a bignum
;;;; otherwise. A bignum is an object with the widetag #x8F, whose first slot
;;;; holds the number of its digits and whose second its sign, 1 or -1,
;;;; followed by the digits of its magnitude, 30 bits each in 32-bit words,
;;;; least significant first.
;;;;
;;;; In the arithmetic below, magnitudes are lists of digits, least significant
;;;; first, without zero digits at the most significant end; zero is NIL.
;;;;
;;;; Once this file redefines +, -, *, < and the other operators of the
;;;; bootstrap layer, every caller uses the generic operators; the definitions
;;;; here therefore use the fixnum primitives only.
;;;;
;;;; A ratio is an object with the widetag #x9F and two boxed slots, its
;;;; numerator and its denominator: integers without a common divisor, the
;;;; denominator greater than 1 (CLHS 12.1.3). Arithmetic on rationals is exact;
;;;; a rational and a float combine as floats (CLHS 12.1.4.1).
;;;;
;;;; A complex is an object with the widetag #xAF and two boxed slots, its real
;;;; part and its imaginary part: two rationals, the imaginary part not zero, or
;;;; two double floats (CLHS 12.1.5). A real and a complex combine as complexes
;;;; (CLHS 12.1.5.2); the irrational and transcendental functions are in
;;;; 16-irrational.lisp.

(setq *inline-primitives*
      (append *inline-primitives*
              '((%double-high-bits 1 (double-bits drop))
                (%double-low-bits 1 (double-bits swap drop)))))

(defconstant most-positive-fixnum 4611686018427387903)
(defconstant most-negative-fixnum (%fixnum-sub (%fixnum-sub 0 4611686018427387903) 1))

(defconstant +digit-mask+ 1073741823)
(defconstant +digit-base+ 1073741824)

;;; Fixnums of magnitude below this add and subtract without overflow.
(defconstant +half-fixnum+ 2305843009213693952)

(defun %small-p (n)
  (and (%fixnum-less n +half-fixnum+)
       (%fixnum-less (%fixnum-sub 0 +half-fixnum+) n)))

;;; Types

(defun bignump (object) (%fixnum-equal (%widetag-of object) 143))
(defun double-float-p (object) (%fixnum-equal (%widetag-of object) 111))
(defun integerp (object) (or (fixnump object) (bignump object)))
(defun floatp (object) (double-float-p object))
(defun ratiop (object) (%fixnum-equal (%widetag-of object) 159))
(defun rationalp (object) (or (integerp object) (ratiop object)))
(defun realp (object) (or (rationalp object) (double-float-p object)))
(defun complexp (object) (%fixnum-equal (%widetag-of object) 175))
(defun numberp (object) (or (realp object) (complexp object)))

;;; EQL compares numbers of the same type by value, and other objects by
;;; identity.
(defun eql (a b)
  (cond ((eq a b) t)
        ((and (bignump a) (bignump b)) (%fixnum-equal (%integer-compare a b) 0))
        ((and (ratiop a) (ratiop b))
         (and (eql (%object-ref a 0) (%object-ref b 0)) (eql (%object-ref a 1) (%object-ref b 1))))
        ((and (complexp a) (complexp b))
         (and (eql (%object-ref a 0) (%object-ref b 0)) (eql (%object-ref a 1) (%object-ref b 1))))
        ((and (double-float-p a) (double-float-p b))
         (and (%fixnum-equal (%double-high-bits a) (%double-high-bits b))
              (%fixnum-equal (%double-low-bits a) (%double-low-bits b))))
        (t nil)))

(defun %not-a-number (object) (error "Not a number:" object))
(defun %division-by-zero (dividend) (error "Division by zero:" dividend))

;;; Magnitudes

(defun %mag-length (mag)
  (if (null mag) 0 (%fixnum-add 1 (%mag-length (cdr mag)))))

(defun %mag-normalize (mag) (reverse (%drop-zeros (reverse mag))))
(defun %drop-zeros (digits)
  (if (and digits (%fixnum-equal (car digits) 0)) (%drop-zeros (cdr digits)) digits))

;;; The magnitude of the fixnum N: N may be negative, and its remainders keep
;;; its sign, so that MOST-NEGATIVE-FIXNUM is never negated.
(defun %fixnum-mag (n)
  (if (%fixnum-equal n 0)
      nil
      (let ((digit (%fixnum-remainder n +digit-base+)))
        (cons (if (%fixnum-less digit 0) (%fixnum-sub 0 digit) digit)
              (%fixnum-mag (%fixnum-quotient n +digit-base+))))))

(defun %mag-add (a b carry)
  (if (and (null a) (null b))
      (if (%fixnum-equal carry 0) nil (list carry))
      (let ((sum (%fixnum-add (%fixnum-add (if a (car a) 0) (if b (car b) 0)) carry)))
        (cons (%fixnum-logand sum +digit-mask+)
              (%mag-add (cdr a) (cdr b) (%fixnum-shift sum -30))))))

;;; A minus B, where A is not less than B.
(defun %mag-sub (a b) (%mag-normalize (%mag-sub-1 a b 0)))
(defun %mag-sub-1 (a b borrow)
  (if (null a)
      nil
      (let ((difference (%fixnum-sub (%fixnum-sub (car a) (if b (car b) 0)) borrow)))
        (if (%fixnum-less difference 0)
            (cons (%fixnum-add difference +digit-base+) (%mag-sub-1 (cdr a) (cdr b) 1))
            (cons difference (%mag-sub-1 (cdr a) (cdr b) 0))))))

;;; -1, 0 or 1 as A is less than, equal to or greater than B.
(defun %mag-compare (a b)
  (let ((la (%mag-length a)) (lb (%mag-length b)))
    (cond ((%fixnum-less la lb) -1)
          ((%fixnum-less lb la) 1)
          (t (%digits-compare (reverse a) (reverse b))))))
(defun %digits-compare (a b)
  (cond ((null a) 0)
        ((%fixnum-less (car a) (car b)) -1)
        ((%fixnum-less (car b) (car a)) 1)
        (t (%digits-compare (cdr a) (cdr b)))))

(defun %mag-mul-digit (a digit carry)
  (if (null a)
      (if (%fixnum-equal carry 0) nil (list carry))
      (let ((product (%fixnum-add (%fixnum-mul (car a) digit) carry)))
        (cons (%fixnum-logand product +digit-mask+)
              (%mag-mul-digit (cdr a) digit (%fixnum-shift product -30))))))

(defun %mag-mul (a b)
  (if (or (null a) (null b))
      nil
      (%mag-normalize
       (%mag-add (%mag-mul-digit b (car a) 0)
                 (let ((rest (%mag-mul (cdr a) b)))
                   (if rest (cons 0 rest) nil))
                 0))))

;;; The magnitude shifted left by COUNT bits.
(defun %mag-shift-left (mag count)
  (cond ((null mag) nil)
        ((%fixnum-less-equal 30 count) (cons 0 (%mag-shift-left mag (%fixnum-sub count 30))))
        ((%fixnum-equal count 0) mag)
        (t (%mag-normalize (%mag-shift-left-1 mag count 0)))))
(defun %mag-shift-left-1 (mag count carry)
  (if (null mag)
      (list carry)
      (let ((shifted (%fixnum-logior (%fixnum-shift (car mag) count) carry)))
        (cons (%fixnum-logand shifted +digit-mask+)
              (%mag-shift-left-1 (cdr mag) count (%fixnum-shift shifted -30))))))

;;; Divides the magnitude A by the digit DIGIT; returns the quotient and the
;;; remainder, as two values.
(defun %mag-divide-digit (a digit)
  (let ((quotient nil) (remainder 0))
    (dolist (d (reverse a))
      (let ((current (%fixnum-add (%fixnum-shift remainder 30) d)))
        (setq quotient (cons (%fixnum-quotient current digit) quotient))
        (setq remainder (%fixnum-remainder current digit))))
    (values (%mag-normalize quotient) remainder)))

;;; Divides the magnitude A by the magnitude B; returns the quotient and the
;;; remainder, as two values. A divisor of more than one digit is divided by
;;; Algorithm D of D. E. Knuth, The Art of Computer Programming, volume 2,
;;; Seminumerical Algorithms, 3rd edition, section 4.3.1, one digit of the
;;; quotient at a time; with digits of 30 bits, every intermediate value is a
;;; fixnum.
(defun %mag-divide (a b)
  (cond ((null (cdr b))
         (multiple-value-bind (quotient remainder) (%mag-divide-digit a (car b))
           (values quotient (%fixnum-mag remainder))))
        ((%fixnum-less (%mag-compare a b) 0) (values nil a))
        (t (%mag-divide-knuth a b))))

(defun %digit-leading-zeros (digit)
  "The number of leading zero bits of the 30-bit DIGIT, which is not zero."
  (let ((count 0))
    (loop
      (when (%fixnum-less-equal 536870912 digit) (return count))
      (setq digit (%fixnum-shift digit 1) count (%fixnum-add count 1)))))

(defun %mag-to-digits (mag length)
  "A simple vector of LENGTH digits, those of the magnitude MAG, least
significant first, followed by zeros."
  (let ((vector (%make-simple-vector length)) (index 1))
    (do ((i 0 (%fixnum-add i 1))) ((%fixnum-equal i length))
      (%object-set vector (%fixnum-add i 1) 0))
    (dolist (digit mag vector)
      (%object-set vector index digit)
      (setq index (%fixnum-add index 1)))))

(defun %digits-to-mag (vector start end)
  "The magnitude of the digits of VECTOR from START below END."
  (let ((mag nil))
    (do ((i (%fixnum-sub end 1) (%fixnum-sub i 1))) ((%fixnum-less i start))
      (setq mag (cons (%object-ref vector (%fixnum-add i 1)) mag)))
    (%mag-normalize mag)))

(defun %mag-divide-knuth (a b)
  "The quotient and remainder of the magnitude A by the magnitude B, of two
digits or more and not greater than A, by Algorithm D (Knuth, section 4.3.1)."
  (let* ((n (%mag-length b))
         (m (%fixnum-sub (%mag-length a) n))
         ;; D1: shift both so that the divisor's leading digit has its top bit set.
         (shift (%digit-leading-zeros (car (last b))))
         (u (%mag-to-digits (%mag-shift-left a shift) (%fixnum-add (%fixnum-add m n) 1)))
         (v (%mag-to-digits (%mag-shift-left b shift) n))
         (v1 (%object-ref v n))
         (v2 (%object-ref v (%fixnum-sub n 1)))
         (quotient nil))
    (flet ((u (i) (%object-ref u (%fixnum-add i 1)))
           (set-u (i digit) (%object-set u (%fixnum-add i 1) digit))
           (v (i) (%object-ref v (%fixnum-add i 1))))
      ;; D2 to D7: one digit of the quotient for each J, from the most significant.
      (do ((j m (%fixnum-sub j 1))) ((%fixnum-less j 0))
        ;; D3: estimate the digit from the leading two digits, then correct it.
        (let* ((top (%fixnum-add (%fixnum-shift (u (%fixnum-add j n)) 30) (u (%fixnum-add j (%fixnum-sub n 1)))))
               (qhat (%fixnum-quotient top v1))
               (rhat (%fixnum-remainder top v1)))
          (loop
            (if (and (%fixnum-less rhat +digit-base+)
                     (or (%fixnum-less-equal +digit-base+ qhat)
                         (%fixnum-less (%fixnum-add (%fixnum-shift rhat 30) (u (%fixnum-add j (%fixnum-sub n 2))))
                                       (%fixnum-mul qhat v2))))
                (setq qhat (%fixnum-sub qhat 1) rhat (%fixnum-add rhat v1))
                (return)))
          ;; D4: subtract QHAT times the divisor from the digits at J.
          (let ((carry 0) (borrow 0))
            (do ((i 0 (%fixnum-add i 1))) ((%fixnum-equal i n))
              (let* ((product (%fixnum-add (%fixnum-mul qhat (v i)) carry))
                     (difference (%fixnum-sub (%fixnum-sub (u (%fixnum-add i j)) (%fixnum-logand product +digit-mask+))
                                              borrow)))
                (setq carry (%fixnum-shift product -30))
                (if (%fixnum-less difference 0)
                    (progn (set-u (%fixnum-add i j) (%fixnum-add difference +digit-base+)) (setq borrow 1))
                    (progn (set-u (%fixnum-add i j) difference) (setq borrow 0)))))
            (let ((difference (%fixnum-sub (%fixnum-sub (u (%fixnum-add j n)) carry) borrow)))
              (if (%fixnum-less difference 0)
                  ;; D6: the estimate was one too large; add the divisor back.
                  (let ((carry 0))
                    (set-u (%fixnum-add j n) (%fixnum-add difference +digit-base+))
                    (setq qhat (%fixnum-sub qhat 1))
                    (do ((i 0 (%fixnum-add i 1))) ((%fixnum-equal i n))
                      (let ((sum (%fixnum-add (%fixnum-add (u (%fixnum-add i j)) (v i)) carry)))
                        (set-u (%fixnum-add i j) (%fixnum-logand sum +digit-mask+))
                        (setq carry (%fixnum-shift sum -30))))
                    (set-u (%fixnum-add j n)
                           (%fixnum-logand (%fixnum-add (u (%fixnum-add j n)) carry) +digit-mask+)))
                  (set-u (%fixnum-add j n) difference))))
          ;; D5: the digit of the quotient.
          (setq quotient (cons qhat quotient))))
      ;; D8: the remainder is the low N digits, shifted back.
      (let ((remainder nil))
        (do ((i (%fixnum-sub n 1) (%fixnum-sub i 1))) ((%fixnum-less i 0))
          (setq remainder
                (cons (%fixnum-logand
                       (%fixnum-logior (%fixnum-shift (u i) (%fixnum-sub 0 shift))
                                       (%fixnum-shift (u (%fixnum-add i 1)) (%fixnum-sub 30 shift)))
                       +digit-mask+)
                      remainder)))
        (values (%mag-normalize quotient) (%mag-normalize remainder))))))

;;; Integers as signs and magnitudes

(defun %integer-sign (n)
  (if (fixnump n)
      (if (%fixnum-less n 0) -1 1)
      (%object-ref n 1)))

(defun %integer-mag (n)
  (if (fixnump n)
      (%fixnum-mag n)
      (%bignum-digits n 0 (%object-ref n 0))))
(defun %bignum-digits (bignum index count)
  (if (%fixnum-equal index count)
      nil
      (cons (%raw-ref32 bignum index) (%bignum-digits bignum (%fixnum-add index 1) count))))

;;; The integer of SIGN and MAG: a fixnum when it is in range.
(defun %make-integer (sign mag)
  (let* ((mag (%mag-normalize mag))
         (count (%mag-length mag)))
    (cond ((null mag) 0)
          ((or (%fixnum-less count 3)
               (and (%fixnum-equal count 3) (%fixnum-less (caddr mag) 4)))
           (let ((value (%fixnum-add (car mag)
                                     (%fixnum-add (%fixnum-shift (if (cdr mag) (cadr mag) 0) 30)
                                                  (%fixnum-shift (if (cddr mag) (caddr mag) 0) 60)))))
             (if (%fixnum-less sign 0) (%fixnum-sub 0 value) value)))
          ((and (%fixnum-less sign 0) (%fixnum-equal count 3) (%fixnum-equal (caddr mag) 4)
                (%fixnum-equal (car mag) 0) (%fixnum-equal (cadr mag) 0))
           most-negative-fixnum)
          (t (%make-bignum sign mag count)))))

(defun %make-bignum (sign mag count)
  (let ((bignum (%allocate-object 143 2 (%fixnum-add 2 (%fixnum-shift (%fixnum-add count 1) -1))))
        (index 0))
    (%object-set bignum 0 count)
    (%object-set bignum 1 sign)
    (dolist (digit mag)
      (%raw-set32 bignum index digit)
      (setq index (%fixnum-add index 1)))
    bignum))

(defun %integer-add (a b)
  (let ((sa (%integer-sign a)) (sb (%integer-sign b))
        (ma (%integer-mag a)) (mb (%integer-mag b)))
    (cond ((%fixnum-equal sa sb) (%make-integer sa (%mag-add ma mb 0)))
          ((%fixnum-less (%mag-compare ma mb) 0) (%make-integer sb (%mag-sub mb ma)))
          (t (%make-integer sa (%mag-sub ma mb))))))

(defun %integer-negate (n)
  (cond ((and (fixnump n) (not (%fixnum-equal n most-negative-fixnum))) (%fixnum-sub 0 n))
        (t (%make-integer (%fixnum-sub 0 (%integer-sign n)) (%integer-mag n)))))

(defun %integer-mul (a b)
  (%make-integer (%fixnum-mul (%integer-sign a) (%integer-sign b))
                 (%mag-mul (%integer-mag a) (%integer-mag b))))

(defun %integer-compare (a b)
  (let ((sa (%integer-sign a)) (sb (%integer-sign b)))
    (cond ((and (fixnump a) (fixnump b))
           (cond ((%fixnum-less a b) -1) ((%fixnum-less b a) 1) (t 0)))
          ((%fixnum-less sa sb) -1)
          ((%fixnum-less sb sa) 1)
          (t (%fixnum-mul sa (%mag-compare (%integer-mag a) (%integer-mag b)))))))

;;; The quotient and remainder of A by B, truncated toward zero.
(defun %integer-truncate (a b)
  (cond ((eql b 0) (%division-by-zero a))
        ((and (fixnump a) (fixnump b)
              (not (and (%fixnum-equal a most-negative-fixnum) (%fixnum-equal b -1))))
         (values (%fixnum-quotient a b) (%fixnum-remainder a b)))
        (t (multiple-value-bind (quotient remainder) (%mag-divide (%integer-mag a) (%integer-mag b))
             (values (%make-integer (%fixnum-mul (%integer-sign a) (%integer-sign b)) quotient)
                     (%make-integer (%integer-sign a) remainder))))))

;;; Doubles

;;; Floating-point exceptions outside the operations of the VLM, which trap on
;;; their own (plan decision 2.20): conversions and functions that compute
;;; their results from the bits of doubles.

(defun %float-trap-enabled-p (bit)
  "Whether the trap of the floating-point exception of BIT is enabled: 1
overflow, 2 underflow, 4 division by zero, 8 invalid operation."
  (%fixnum-equal (%fixnum-logand (%float-trap-mask) bit) 0))

(defun %float-exception (bit condition operation operands result)
  "Signals the error CONDITION of OPERATION on OPERANDS when the trap of the
exception of BIT is enabled; otherwise returns RESULT, the result of IEEE 754
for it."
  (if (%float-trap-enabled-p bit)
      (error condition :operation operation :operands operands)
      result))

(defun %infinite-double-p (x)
  "Whether the double X is an infinity or a NaN."
  (%fixnum-equal (%fixnum-logand (%fixnum-shift (%double-high-bits x) -20) 2047) 2047))

(defun %double (n)
  (cond ((double-float-p n) n)
        ((fixnump n) (%double-from-fixnum n))
        ((ratiop n) (%ratio-to-double n))
        ;; A bignum is rounded to the nearest double, ties to even.
        ((bignump n)
         (let ((magnitude (%integer-to-double (abs n) 0)))
           (when (%infinite-double-p magnitude)
             (setq magnitude (%float-exception 1 'floating-point-overflow 'float (list n) magnitude)))
           (if (%fixnum-less (%integer-sign n) 0)
               (%double-sub (%double-from-fixnum 0) magnitude)
               magnitude)))
        (t (%not-a-number n))))

;;; The integer toward zero from the double X, exactly.
(defun %double-to-integer (x)
  (if (and (%double-less (%double (%fixnum-sub 0 +half-fixnum+)) x)
           (%double-less x (%double +half-fixnum+)))
      (%double-truncate x)
      (let* ((high (%double-high-bits x))
             (low (%double-low-bits x))
             (exponent (%fixnum-sub (%fixnum-logand (%fixnum-shift high -20) 2047) 1075))
             (mantissa (%fixnum-logior (%fixnum-shift (%fixnum-logior (%fixnum-logand high 1048575)
                                                                      1048576)
                                                      32)
                                       low))
             (magnitude (ash mantissa exponent)))
        (if (%fixnum-equal (%fixnum-logand high 2147483648) 0)
            magnitude
            (%integer-negate magnitude)))))

;;; Ratios

(defun numerator (rational)
  "The numerator of RATIONAL in lowest terms."
  (cond ((integerp rational) rational)
        ((ratiop rational) (%object-ref rational 0))
        (t (error 'type-error :datum rational :expected-type 'rational))))
(defun denominator (rational)
  "The denominator of RATIONAL in lowest terms, a positive integer."
  (cond ((integerp rational) 1)
        ((ratiop rational) (%object-ref rational 1))
        (t (error 'type-error :datum rational :expected-type 'rational))))

(defun %make-ratio (numerator denominator)
  "A ratio of NUMERATOR and DENOMINATOR, which are already in lowest terms."
  (let ((ratio (%allocate-object 159 2 2)))
    (%object-set ratio 0 numerator)
    (%object-set ratio 1 denominator)
    ratio))

(defun %make-rational (numerator denominator)
  "The rational NUMERATOR / DENOMINATOR, of two integers, in lowest terms: an
integer when the denominator divides the numerator."
  (when (zerop denominator) (%division-by-zero numerator))
  (when (minusp denominator)
    (setq numerator (- numerator))
    (setq denominator (- denominator)))
  (let ((divisor (%gcd2 (abs numerator) denominator)))
    (unless (eql divisor 1)
      (setq numerator (truncate numerator divisor))
      (setq denominator (truncate denominator divisor)))
    (if (eql denominator 1) numerator (%make-ratio numerator denominator))))

(defun %rational-add (a b)
  (%make-rational (+ (* (numerator a) (denominator b)) (* (numerator b) (denominator a)))
                  (* (denominator a) (denominator b))))
(defun %rational-mul (a b)
  (%make-rational (* (numerator a) (numerator b)) (* (denominator a) (denominator b))))
(defun %rational-div (a b)
  (%make-rational (* (numerator a) (denominator b)) (* (denominator a) (numerator b))))
(defun %rational-compare (a b)
  (%integer-compare (* (numerator a) (denominator b)) (* (numerator b) (denominator a))))

;;; The double nearest the ratio R, rounded to nearest, ties to even: the
;;; quotient of the numerator by the denominator to 55 bits or more, with the
;;; remainder folded into a sticky bit.
(defun %ratio-to-double (r)
  (let* ((numerator (abs (numerator r)))
         (denominator (denominator r))
         (shift (+ 55 (- (integer-length denominator) (integer-length numerator)))))
    (multiple-value-bind (quotient remainder)
        (if (minusp shift)
            (truncate numerator (ash denominator (- shift)))
            (truncate (ash numerator shift) denominator))
      (let ((magnitude (%integer-to-double (+ (* 2 quotient) (if (zerop remainder) 0 1)) (- (+ shift 1)))))
        ;; A ratio is not zero, so a zero is an underflow.
        (cond ((%infinite-double-p magnitude)
               (setq magnitude (%float-exception 1 'floating-point-overflow 'float (list r) magnitude)))
              ((zerop magnitude)
               (setq magnitude (%float-exception 2 'floating-point-underflow 'float (list r) magnitude))))
        (if (minusp (numerator r)) (%double-sub (%double-from-fixnum 0) magnitude) magnitude)))))

;;; Complex numbers

(defun %make-complex (real imaginary)
  "A complex of the parts REAL and IMAGINARY, which are already of one type."
  (let ((complex (%allocate-object 175 2 2)))
    (%object-set complex 0 real)
    (%object-set complex 1 imaginary)
    complex))

(defun complex (realpart &optional (imagpart 0))
  "The number whose real part is REALPART and whose imaginary part is IMAGPART:
REALPART itself when both are rational and IMAGPART is zero; otherwise a
complex, of floats when either part is a float (CLHS, COMPLEX)."
  (unless (realp realpart) (error 'type-error :datum realpart :expected-type 'real))
  (unless (realp imagpart) (error 'type-error :datum imagpart :expected-type 'real))
  (cond ((and (rationalp realpart) (rationalp imagpart))
         (if (eql imagpart 0) realpart (%make-complex realpart imagpart)))
        (t (%make-complex (%double realpart) (%double imagpart)))))

(defun realpart (number)
  "The real part of NUMBER."
  (cond ((complexp number) (%object-ref number 0))
        ((realp number) number)
        (t (error 'type-error :datum number :expected-type 'number))))

(defun imagpart (number)
  "The imaginary part of NUMBER: for a real, a zero of its type."
  (cond ((complexp number) (%object-ref number 1))
        ;; For a float, (* 0 NUMBER), whose sign is that of NUMBER (CLHS, IMAGPART).
        ((double-float-p number) (* 0 number))
        ((realp number) 0)
        (t (error 'type-error :datum number :expected-type 'number))))

(defun %complex-add (a b)
  (complex (%add2 (realpart a) (realpart b)) (%add2 (imagpart a) (imagpart b))))
(defun %complex-sub (a b)
  (complex (%sub2 (realpart a) (realpart b)) (%sub2 (imagpart a) (imagpart b))))
(defun %complex-mul (a b)
  (let ((ar (realpart a)) (ai (imagpart a)) (br (realpart b)) (bi (imagpart b)))
    (complex (%sub2 (%mul2 ar br) (%mul2 ai bi)) (%add2 (%mul2 ar bi) (%mul2 ai br)))))

;;; The quotient of the complexes A and B: exactly for rationals, and for
;;; floats by Smith's method, which scales by the larger part of B to avoid
;;; overflow in its squared magnitude.
(defun %complex-div (a b)
  (let ((ar (realpart a)) (ai (imagpart a)) (br (realpart b)) (bi (imagpart b)))
    (cond ((and (rationalp br) (rationalp bi) (rationalp ar) (rationalp ai))
           (let ((denominator (%add2 (%mul2 br br) (%mul2 bi bi))))
             (when (zerop denominator) (%division-by-zero a))
             (complex (%div2 (%add2 (%mul2 ar br) (%mul2 ai bi)) denominator)
                      (%div2 (%sub2 (%mul2 ai br) (%mul2 ar bi)) denominator))))
          ((and (zerop br) (zerop bi)) (%division-by-zero a))
          ((not (%fixnum-less (%compare2 (abs br) (abs bi)) 0))
           (let* ((ratio (%div2 bi br)) (denominator (%add2 br (%mul2 bi ratio))))
             (complex (%div2 (%add2 ar (%mul2 ai ratio)) denominator)
                      (%div2 (%sub2 ai (%mul2 ar ratio)) denominator))))
          (t (let* ((ratio (%div2 br bi)) (denominator (%add2 (%mul2 br ratio) bi)))
               (complex (%div2 (%add2 (%mul2 ar ratio) ai) denominator)
                        (%div2 (%sub2 (%mul2 ai ratio) ar) denominator)))))))

;;; Whether the numbers A and B are equal by =: a complex equals another
;;; number when their real parts and their imaginary parts are equal.
(defun %number-equal2 (a b)
  (if (or (complexp a) (complexp b))
      (and (numberp a) (numberp b)
           (%fixnum-equal (%compare2 (realpart a) (realpart b)) 0)
           (%fixnum-equal (%compare2 (imagpart a) (imagpart b)) 0))
      (%fixnum-equal (%compare2 a b) 0)))

;;; Generic operations of two arguments

(defun %add2 (a b)
  (cond ((and (fixnump a) (fixnump b) (%small-p a) (%small-p b)) (%fixnum-add a b))
        ((and (integerp a) (integerp b)) (%integer-add a b))
        ((and (rationalp a) (rationalp b)) (%rational-add a b))
        ((or (complexp a) (complexp b)) (%complex-add a b))
        (t (%double-add (%double a) (%double b)))))

(defun %sub2 (a b)
  (cond ((and (fixnump a) (fixnump b) (%small-p a) (%small-p b)) (%fixnum-sub a b))
        ((and (integerp a) (integerp b)) (%integer-add a (%integer-negate b)))
        ((and (rationalp a) (rationalp b)) (%rational-add a (%rational-mul b -1)))
        ((or (complexp a) (complexp b)) (%complex-sub a b))
        (t (%double-sub (%double a) (%double b)))))

(defun %mul2 (a b)
  (cond ((and (fixnump a) (fixnump b)
              (%fixnum-less a 2147483648) (%fixnum-less -2147483648 a)
              (%fixnum-less b 2147483648) (%fixnum-less -2147483648 b))
         (%fixnum-mul a b))
        ((and (integerp a) (integerp b)) (%integer-mul a b))
        ((and (rationalp a) (rationalp b)) (%rational-mul a b))
        ((or (complexp a) (complexp b)) (%complex-mul a b))
        (t (%double-mul (%double a) (%double b)))))

(defun %div2 (a b)
  (cond ((and (integerp a) (integerp b))
         (multiple-value-bind (quotient remainder) (%integer-truncate a b)
           (if (eql remainder 0) quotient (%make-rational a b))))
        ((and (rationalp a) (rationalp b))
         (if (zerop b) (%division-by-zero a) (%rational-div a b)))
        ((or (complexp a) (complexp b)) (%complex-div a b))
        (t (let ((divisor (%double b)))
             (if (%double-equal divisor (%double-from-fixnum 0))
                 (%division-by-zero a)
                 (%double-div (%double a) divisor))))))

;;; -1, 0 or 1 as A is less than, equal to or greater than B.
(defun %compare2 (a b)
  (cond ((and (integerp a) (integerp b)) (%integer-compare a b))
        ((and (rationalp a) (rationalp b)) (%rational-compare a b))
        ((complexp a) (error 'type-error :datum a :expected-type 'real))
        ((complexp b) (error 'type-error :datum b :expected-type 'real))
        (t (let ((x (%double a)) (y (%double b)))
             (cond ((%double-less x y) -1) ((%double-less y x) 1) (t 0))))))

;;; The generic operators

;;; The functions below are defined before the operators that use them: the
;;; compiler calls the operators as soon as they are redefined.
(defun %fold (function initial numbers)
  (if (null numbers)
      initial
      (%fold-1 function (%check-number (car numbers)) (cdr numbers))))
(defun %fold-1 (function result numbers)
  (if (null numbers)
      result
      (%fold-1 function (funcall function result (car numbers)) (cdr numbers))))
(defun %check-number (object) (if (numberp object) object (%not-a-number object)))

(defun + (&rest numbers) (%fold #'%add2 0 numbers))
(defun * (&rest numbers) (%fold #'%mul2 1 numbers))

(defun - (number &rest numbers)
  (if (null numbers)
      (if (double-float-p number) (%double-mul number (%double -1)) (%sub2 0 number))
      (%fold-1 #'%sub2 number numbers)))

(defun / (number &rest numbers)
  (if (null numbers)
      (%div2 1 number)
      (%fold-1 #'%div2 number numbers)))

;;; Comparisons: each pair of adjacent arguments satisfies TEST, a predicate
;;; of the result of %COMPARE2.
(defun %compare-all (test numbers)
  (cond ((null (cdr numbers)) (%check-number (car numbers)) t)
        ((funcall test (%compare2 (car numbers) (cadr numbers))) (%compare-all test (cdr numbers)))
        (t nil)))
(defun %all-equal (number numbers)
  (cond ((null numbers) t)
        ((%number-equal2 number (%check-number (car numbers))) (%all-equal number (cdr numbers)))
        (t nil)))
(defun = (number &rest numbers)
  (%check-number number)
  (%all-equal number numbers))
(defun < (number &rest numbers)
  (%compare-all (lambda (c) (%fixnum-equal c -1)) (cons number numbers)))
(defun > (number &rest numbers)
  (%compare-all (lambda (c) (%fixnum-equal c 1)) (cons number numbers)))
(defun <= (number &rest numbers)
  (%compare-all (lambda (c) (not (%fixnum-equal c 1))) (cons number numbers)))
(defun >= (number &rest numbers)
  (%compare-all (lambda (c) (not (%fixnum-equal c -1))) (cons number numbers)))
(defun /= (number &rest numbers)
  (cond ((null numbers) (%check-number number) t)
        ((%any-equal number numbers) nil)
        (t (apply #'/= numbers))))
(defun %any-equal (number numbers)
  (cond ((null numbers) nil)
        ((%number-equal2 number (car numbers)) t)
        (t (%any-equal number (cdr numbers)))))

(defun max (number &rest numbers)
  (%fold-1 (lambda (a b) (if (%fixnum-less (%compare2 a b) 0) b a)) (%check-number number) numbers))
(defun min (number &rest numbers)
  (%fold-1 (lambda (a b) (if (%fixnum-less 0 (%compare2 a b)) b a)) (%check-number number) numbers))

(defun 1+ (number) (%add2 number 1))
(defun 1- (number) (%sub2 number 1))
(defun zerop (number)
  (if (complexp number)
      (and (zerop (realpart number)) (zerop (imagpart number)))
      (%fixnum-equal (%compare2 number 0) 0)))
(defun plusp (number) (%fixnum-equal (%compare2 number 0) 1))
(defun minusp (number) (%fixnum-equal (%compare2 number 0) -1))
(defun abs (number)
  "The absolute value of NUMBER; for a complex, its magnitude."
  (if (complexp number) (%complex-abs number) (if (minusp number) (- number) number)))
(defun signum (number)
  (cond ((zerop number) number)
        ((complexp number) (/ number (abs number)))
        ((double-float-p number) (if (minusp number) (%double -1) (%double 1)))
        ((minusp number) -1)
        (t 1)))
(defun evenp (integer)
  (unless (integerp integer) (error 'type-error :datum integer :expected-type 'integer))
  (%fixnum-equal (%fixnum-logand (if (fixnump integer) integer (car (%integer-mag integer))) 1) 0))
(defun oddp (integer) (not (evenp integer)))

;;; Division

(defun truncate (number &optional (divisor 1))
  "Returns the quotient of NUMBER by DIVISOR toward zero, and the remainder."
  (cond ((and (integerp number) (integerp divisor)) (%integer-truncate number divisor))
        ((and (rationalp number) (rationalp divisor))
         (when (zerop divisor) (%division-by-zero number))
         ;; Exactly: the quotient of NUMBER by DIVISOR is a ratio of two integers.
         (let ((quotient (%integer-truncate (* (numerator number) (denominator divisor))
                                            (* (denominator number) (numerator divisor)))))
           (values quotient (- number (* quotient divisor)))))
        (t (let ((quotient (%double-to-integer (%double (%div2 number divisor)))))
        (values quotient (%sub2 number (%mul2 quotient divisor))))))))

(defun floor (number &optional (divisor 1))
  "Returns the quotient of NUMBER by DIVISOR toward negative infinity, and the
remainder."
  (multiple-value-bind (quotient remainder) (truncate number divisor)
    (if (and (not (zerop remainder)) (not (eq (minusp remainder) (minusp divisor))))
        (values (%sub2 quotient 1) (%add2 remainder divisor))
        (values quotient remainder))))

(defun ceiling (number &optional (divisor 1))
  "Returns the quotient of NUMBER by DIVISOR toward positive infinity, and the
remainder."
  (multiple-value-bind (quotient remainder) (truncate number divisor)
    (if (and (not (zerop remainder)) (eq (minusp remainder) (minusp divisor)))
        (values (%add2 quotient 1) (%sub2 remainder divisor))
        (values quotient remainder))))

(defun round (number &optional (divisor 1))
  "Returns the quotient of NUMBER by DIVISOR to the nearest integer, ties to
even, and the remainder."
  (multiple-value-bind (quotient remainder) (floor number divisor)
    (let ((twice (%mul2 remainder 2)))
      (let ((comparison (%compare2 (abs twice) (abs divisor))))
        (if (or (%fixnum-equal comparison 1)
                (and (%fixnum-equal comparison 0) (oddp quotient)))
            (values (%add2 quotient 1) (%sub2 remainder divisor))
            (values quotient remainder))))))

(defun mod (number divisor) (nth-value 1 (floor number divisor)))
(defun rem (number divisor) (nth-value 1 (truncate number divisor)))

;;; Integers

(defun ash (integer count)
  "Shifts INTEGER left by COUNT bits, or right when COUNT is negative."
  (cond ((%fixnum-equal count 0) integer)
        ((%fixnum-less count 0)
         (if (fixnump integer)
             (%fixnum-shift integer (if (%fixnum-less count -62) -62 count))
             (values (floor integer (ash 1 (%fixnum-sub 0 count))))))
        ((and (fixnump integer) (%fixnum-less count 61)
              (%fixnum-less integer (%fixnum-shift 1 (%fixnum-sub 61 count)))
              (%fixnum-less (%fixnum-sub 0 (%fixnum-shift 1 (%fixnum-sub 61 count))) integer))
         (%fixnum-shift integer count))
        (t (%make-integer (%integer-sign integer) (%mag-shift-left (%integer-mag integer) count)))))

(defun %check-fixnum (object)
  (if (fixnump object) object (error "Not supported on bignums in the proof of concept:" object)))
(defun logand (&rest integers)
  (%fold (lambda (a b) (%fixnum-logand a (%check-fixnum b))) -1 integers))
(defun logior (&rest integers)
  (%fold (lambda (a b) (%fixnum-logior a (%check-fixnum b))) 0 integers))
(defun logxor (&rest integers)
  (%fold (lambda (a b) (%fixnum-logxor a (%check-fixnum b))) 0 integers))
(defun lognot (integer) (%fixnum-sub -1 (%check-fixnum integer)))

(defun gcd (&rest integers)
  "The greatest common divisor of INTEGERS, non-negative; 0 for none (CLHS, GCD)."
  (let ((result 0))
    (dolist (integer integers result)
      (unless (integerp integer) (error 'type-error :datum integer :expected-type 'integer))
      (setq result (%gcd2 result (abs integer))))))
(defun %gcd2 (a b) (if (zerop b) a (%gcd2 b (rem a b))))

(defun lcm (&rest integers)
  "The least common multiple of INTEGERS, non-negative; 1 for none (CLHS, LCM)."
  (let ((result 1))
    (dolist (integer integers result)
      (unless (integerp integer) (error 'type-error :datum integer :expected-type 'integer))
      (setq result (if (or (zerop result) (zerop integer))
                       0
                       (truncate (abs (* result integer)) (%gcd2 result (abs integer))))))))

(defun expt (base power)
  "BASE raised to POWER."
  (cond ((not (integerp power)) (%expt-general base power))
        ;; A float whose positive power overflows has a negative power that
        ;; may still be finite or subnormal: it is computed from the
        ;; reciprocal, whose powers underflow only when the result does.
        ((minusp power)
         (if (double-float-p base)
             (let ((positive (let ((mask (%float-trap-mask)))
                               (unwind-protect
                                    (progn (%set-float-trap-mask (%fixnum-logior mask 1))
                                           (expt base (- power)))
                                 (%set-float-trap-mask mask)))))
               (if (%infinite-double-p positive)
                   (expt (/ 1 base) (- power))
                   (/ 1 positive)))
             (/ 1 (expt base (- power)))))
        ((zerop power) (cond ((double-float-p base) (%double 1))
                             ((and (complexp base) (double-float-p (realpart base))) (complex (%double 1) (%double 0)))
                             (t 1)))
        ((evenp power) (let ((half (expt base (ash power -1)))) (* half half)))
        (t (* base (expt base (- power 1))))))

(defun isqrt (integer)
  "The greatest integer whose square is not greater than INTEGER."
  (if (zerop integer)
      0
      (let ((x integer))
        (loop (let ((y (ash (+ x (floor integer x)) -1)))
                (when (>= y x) (return x))
                (setq x y))))))

;;; Floats

(defun float (number &optional prototype) (%double number))
(defun sqrt (number)
  "The principal square root of NUMBER: a complex for a negative real."
  (cond ((complexp number) (%complex-sqrt number))
        ((minusp number) (complex 0 (%double-sqrt (%double (- number)))))
        (t (%double-sqrt (%double number)))))

;;; The magnitude of the complex Z, scaled by its larger part so that squaring
;;; neither overflows nor underflows.
(defun %complex-abs (z)
  (let* ((x (abs (%double (realpart z)))) (y (abs (%double (imagpart z)))) (larger (max x y)))
    (if (zerop larger)
        larger
        (let ((a (/ x larger)) (b (/ y larger)))
          (* larger (%double-sqrt (+ (* a a) (* b b))))))))

;;; The decimal digits of the integer N, most significant first.
(defun %decimal-digits (n)
  (let ((mag (%integer-mag n)) (digits nil))
    (if (null mag)
        (list 0)
        (progn
          (loop (when (null mag) (return))
                (multiple-value-bind (quotient remainder) (%mag-divide-digit mag 10)
                  (setq digits (cons remainder digits))
                  (setq mag quotient)))
          digits))))

;;; Rationals from floats

(defun %double-integer-and-exponent (x)
  "The integer M and the exponent E such that X, a finite double, is M times
two to the power E."
  (let* ((high (%double-high-bits x))
         (low (%double-low-bits x))
         (biased (logand (ash high -20) 2047))
         (fraction (logior (ash (logand high 1048575) 32) low))
         (mantissa (if (zerop biased) fraction (logior fraction (ash 1 52))))
         (exponent (if (zerop biased) -1074 (- biased 1075))))
    (values (if (zerop (logand high 2147483648)) mantissa (- mantissa)) exponent)))

(defun rational (number)
  "The rational equal to NUMBER exactly (CLHS, RATIONAL)."
  (cond ((rationalp number) number)
        ((double-float-p number)
         (multiple-value-bind (mantissa exponent) (%double-integer-and-exponent number)
           (if (minusp exponent)
               (%make-rational mantissa (ash 1 (- exponent)))
               (* mantissa (ash 1 exponent)))))
        (t (error 'type-error :datum number :expected-type 'real))))

(defun %simplest-rational-between (low high)
  "The rational of smallest denominator in the closed interval from LOW to
HIGH, two non-negative rationals, by continued fractions."
  (multiple-value-bind (whole remainder) (floor low)
    (cond ((zerop remainder) whole)
          ((< whole (floor high)) (+ whole 1))
          (t (+ whole (/ 1 (%simplest-rational-between (/ 1 (- high whole)) (/ 1 remainder))))))))

(defun rationalize (number)
  "A rational that converts back to the float NUMBER, of the smallest
denominator among those within half a unit in the last place of it; a
rational is returned as it is (CLHS, RATIONALIZE)."
  (cond ((rationalp number) number)
        ((double-float-p number)
         (if (zerop number)
             0
             (multiple-value-bind (mantissa exponent) (%double-integer-and-exponent number)
               ;; A float whose value is an integer is that integer, as
               ;; SBCL 2.2.9 returns, and so EQUALP to it.
               (when (>= exponent 0) (return-from rationalize (ash mantissa exponent)))
               (let* ((magnitude (abs mantissa))
                      (unit (if (minusp exponent) (%make-rational 1 (ash 1 (- exponent))) (ash 1 exponent)))
                      (value (* magnitude unit))
                      ;; The reals that round to NUMBER lie within half a unit
                      ;; above it, and below it half of the smaller unit at a
                      ;; power of two. The ends round to NUMBER, under ties to
                      ;; even, only when its mantissa is even; otherwise they
                      ;; are left out by a margin far smaller than the unit,
                      ;; which excludes no rational simpler than NUMBER.
                      (margin (if (oddp magnitude) (/ unit (ash 1 64)) 0))
                      (above (- (/ unit 2) margin))
                      (below (- (if (and (= magnitude (ash 1 52)) (> exponent -1074)) (/ unit 4) (/ unit 2))
                                margin))
                      (result (%simplest-rational-between (- value below) (+ value above))))
                 (if (minusp mantissa) (- result) result)))))
        (t (error 'type-error :datum number :expected-type 'real))))
