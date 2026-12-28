;;;; 20-numbers.lisp
;;;; The logical and byte functions of integers, the functions and constants of
;;;; floats, and the limits of the implementation (CLHS 12.1.1, 12.2, 3.4 and
;;;; 5.3).
;;;;
;;;; Copyright (c) 2026 The EigenLisp Contributors. MIT License.
;;;;
;;;; 03-numbers.lisp defines LOGAND, LOGIOR, LOGXOR and LOGNOT on fixnums for
;;;; the boot. This file, loaded last, redefines them on all integers. An
;;;; integer is taken in two's complement, as the standard requires (CLHS
;;;; 12.1.1.3.1), and a bignum is processed 30 bits at a time.

;;; Logical operations

(defconstant +chunk+ 30)
(defconstant +chunk-mask+ 1073741823)

(defun %check-integer (object)
  (unless (integerp object) (error 'type-error :datum object :expected-type 'integer))
  object)

(defun %chunk (integer index)
  "The 30 bits of INTEGER, in two's complement, from bit 30 INDEX."
  (mod (ash integer (- (* +chunk+ index))) 1073741824))

;;; OPERATION, a function of two fixnums, applied bit by bit to the integers A
;;; and B in two's complement.
(defun %logical2 (operation a b)
  (if (and (fixnump a) (fixnump b))
      (funcall operation a b)
      (let* ((count (+ 1 (ceiling (max (integer-length a) (integer-length b)) +chunk+)))
             (sign (funcall operation (if (minusp a) -1 0) (if (minusp b) -1 0)))
             (result 0))
        (dotimes (i count)
          (setq result (+ result (ash (%fixnum-logand (funcall operation (%chunk a i) (%chunk b i)) +chunk-mask+)
                                      (* +chunk+ i)))))
        (if (minusp sign) (- result (ash 1 (* +chunk+ count))) result))))

(defun %fixnum-and (a b) (%fixnum-logand a b))
(defun %fixnum-or (a b) (%fixnum-logior a b))
(defun %fixnum-xor (a b) (%fixnum-logxor a b))

(defun %fold-integers (operation initial integers)
  (let ((result initial))
    (dolist (n integers result)
      (setq result (%logical2 operation result (%check-integer n))))))

;;; Two fixnums, the common case, are combined by the primitives directly.
(defun %two-fixnums-p (integers)
  (and (cdr integers) (null (cddr integers)) (fixnump (car integers)) (fixnump (cadr integers))))

(defun logand (&rest integers)
  (if (%two-fixnums-p integers)
      (%fixnum-logand (car integers) (cadr integers))
      (%fold-integers #'%fixnum-and -1 integers)))
(defun logior (&rest integers)
  (if (%two-fixnums-p integers)
      (%fixnum-logior (car integers) (cadr integers))
      (%fold-integers #'%fixnum-or 0 integers)))
(defun logxor (&rest integers)
  (if (%two-fixnums-p integers)
      (%fixnum-logxor (car integers) (cadr integers))
      (%fold-integers #'%fixnum-xor 0 integers)))
(defun lognot (integer)
  (if (fixnump integer) (%fixnum-sub -1 integer) (- -1 (%check-integer integer))))
(defun logeqv (&rest integers)
  "The bitwise equivalence of INTEGERS, taken left to right; -1 for none."
  (let ((result -1))
    (dolist (integer integers result)
      (setq result (lognot (logxor result integer))))))
(defun lognand (a b)
  (if (and (fixnump a) (fixnump b)) (%fixnum-sub -1 (%fixnum-logand a b)) (lognot (logand a b))))
(defun lognor (a b)
  (if (and (fixnump a) (fixnump b)) (%fixnum-sub -1 (%fixnum-logior a b)) (lognot (logior a b))))
(defun logandc1 (a b)
  (if (and (fixnump a) (fixnump b)) (%fixnum-logand (%fixnum-sub -1 a) b) (logand (lognot a) b)))
(defun logandc2 (a b)
  (if (and (fixnump a) (fixnump b)) (%fixnum-logand a (%fixnum-sub -1 b)) (logand a (lognot b))))
(defun logorc1 (a b)
  (if (and (fixnump a) (fixnump b)) (%fixnum-logior (%fixnum-sub -1 a) b) (logior (lognot a) b)))
(defun logorc2 (a b)
  (if (and (fixnump a) (fixnump b)) (%fixnum-logior a (%fixnum-sub -1 b)) (logior a (lognot b))))
(defun logtest (a b) (not (zerop (logand a b))))

(defun logbitp (index integer)
  "Whether bit INDEX of INTEGER, in two's complement, is 1."
  (unless (and (integerp index) (>= index 0)) (error 'type-error :datum index :expected-type '(integer 0 *)))
  (oddp (ash (%check-integer integer) (- index))))

(defun logcount (integer)
  "The number of 1 bits of a non-negative INTEGER, or of 0 bits of a negative."
  (let ((n (if (minusp (%check-integer integer)) (lognot integer) integer)) (count 0))
    (loop (when (zerop n) (return count))
          (let ((chunk (mod n 1073741824)))
            (loop (when (zerop chunk) (return))
                  (setq chunk (%fixnum-logand chunk (- chunk 1)))
                  (incf count)))
          (setq n (ash n (- +chunk+))))))

;;; Shifts and lengths of bignums work on their digits, 30 bits each, without
;;; the division by a power of two of 03-numbers.lisp.

(defun %mag-shift-right (mag count)
  "The magnitude MAG shifted right by COUNT bits."
  (let ((digits (nthcdr (floor count 30) mag))
        (bits (mod count 30))
        (result nil))
    (if (= bits 0)
        digits
        (loop (when (null digits) (return (nreverse result)))
              (push (%fixnum-logand (%fixnum-logior (%fixnum-shift (car digits) (- bits))
                                                    (%fixnum-shift (if (cdr digits) (cadr digits) 0) (- 30 bits)))
                                    +chunk-mask+)
                    result)
              (setq digits (cdr digits))))))

(defun ash (integer count)
  "INTEGER shifted left by COUNT bits, or right when COUNT is negative."
  (%check-integer integer)
  (%check-integer count)
  (cond ((= count 0) integer)
        ((< count 0)
         (cond ((fixnump integer) (%fixnum-shift integer (if (< count -62) -62 count)))
               ((minusp integer) (- -1 (ash (- -1 integer) count)))
               (t (%make-integer 1 (%mag-shift-right (%integer-mag integer) (- count))))))
        ((and (fixnump integer) (< count 61)
              (< (- (%fixnum-shift 1 (- 61 count))) integer (%fixnum-shift 1 (- 61 count))))
         (%fixnum-shift integer count))
        (t (%make-integer (%integer-sign integer) (%mag-shift-left (%integer-mag integer) count)))))

(defun integer-length (integer)
  "The number of bits needed to represent INTEGER in two's complement, without
the sign."
  (cond ((minusp (%check-integer integer)) (integer-length (- -1 integer)))
        ((fixnump integer)
         (let ((n integer) (bits 0))
           (loop (when (= n 0) (return bits))
                 (setq n (%fixnum-shift n -1))
                 (setq bits (+ bits 1)))))
        (t (let ((count (%object-ref integer 0)))
             (+ (* 30 (- count 1)) (integer-length (%raw-ref32 integer (- count 1))))))))


(defconstant boole-clr 0)
(defconstant boole-set 1)
(defconstant boole-1 2)
(defconstant boole-2 3)
(defconstant boole-c1 4)
(defconstant boole-c2 5)
(defconstant boole-and 6)
(defconstant boole-ior 7)
(defconstant boole-xor 8)
(defconstant boole-eqv 9)
(defconstant boole-nand 10)
(defconstant boole-nor 11)
(defconstant boole-andc1 12)
(defconstant boole-andc2 13)
(defconstant boole-orc1 14)
(defconstant boole-orc2 15)

(defun boole (op integer-1 integer-2)
  "The logical operation OP, one of the constants BOOLE-, of the integers."
  (%check-integer integer-1)
  (%check-integer integer-2)
  (case op
    ((0) 0) ((1) -1) ((2) integer-1) ((3) integer-2)
    ((4) (lognot integer-1)) ((5) (lognot integer-2))
    ((6) (logand integer-1 integer-2)) ((7) (logior integer-1 integer-2))
    ((8) (logxor integer-1 integer-2)) ((9) (logeqv integer-1 integer-2))
    ((10) (lognand integer-1 integer-2)) ((11) (lognor integer-1 integer-2))
    ((12) (logandc1 integer-1 integer-2)) ((13) (logandc2 integer-1 integer-2))
    ((14) (logorc1 integer-1 integer-2)) ((15) (logorc2 integer-1 integer-2))
    (t (error 'type-error :datum op :expected-type '(integer 0 15)))))

;;; Bytes: a byte specifier is a cons of the size and the position.

(defun byte (size position)
  "The byte specifier of SIZE bits from bit POSITION."
  (unless (and (integerp size) (>= size 0)) (error 'type-error :datum size :expected-type '(integer 0 *)))
  (unless (and (integerp position) (>= position 0))
    (error 'type-error :datum position :expected-type '(integer 0 *)))
  (cons size position))
(defun byte-size (bytespec) (car bytespec))
(defun byte-position (bytespec) (cdr bytespec))

(defun %byte-mask (bytespec) (ash (- (ash 1 (byte-size bytespec)) 1) (byte-position bytespec)))

(defun ldb (bytespec integer)
  "The byte BYTESPEC of INTEGER, as a non-negative integer."
  (logand (ash (%check-integer integer) (- (byte-position bytespec))) (- (ash 1 (byte-size bytespec)) 1)))
(defun ldb-test (bytespec integer) (not (zerop (ldb bytespec integer))))
(defun mask-field (bytespec integer) (logand (%check-integer integer) (%byte-mask bytespec)))
(defun dpb (newbyte bytespec integer)
  "INTEGER with its byte BYTESPEC replaced by the low bits of NEWBYTE."
  (let ((mask (%byte-mask bytespec)))
    (logior (logand (%check-integer integer) (lognot mask))
            (logand (ash (%check-integer newbyte) (byte-position bytespec)) mask))))
(defun deposit-field (newbyte bytespec integer)
  "INTEGER with its byte BYTESPEC replaced by the same bits of NEWBYTE."
  (let ((mask (%byte-mask bytespec)))
    (logior (logand (%check-integer integer) (lognot mask)) (logand (%check-integer newbyte) mask))))

;;; (SETF (LDB bytespec place) value) and (SETF (MASK-FIELD bytespec place)
;;; value) store into PLACE and return VALUE.
(%set-setf-expander 'ldb
                    (lambda (arguments value)
                      (let ((v (gensym "VALUE")))
                        (list 'let (list (list v value))
                              (list 'setf (second arguments) (list 'dpb v (first arguments) (second arguments)))
                              v))))
(%set-setf-expander 'mask-field
                    (lambda (arguments value)
                      (let ((v (gensym "VALUE")))
                        (list 'let (list (list v value))
                              (list 'setf (second arguments)
                                    (list 'deposit-field v (first arguments) (second arguments)))
                              v))))

;;; Floats: the only float type of Core is the IEEE 754 double. The types
;;; SHORT-FLOAT, SINGLE-FLOAT and LONG-FLOAT are the same type (CLHS
;;; 12.1.4.2 permits fewer than four float types).

(defun %check-float (object)
  (unless (floatp object) (error 'type-error :datum object :expected-type 'float))
  object)

(defun float-radix (float) (%check-float float) 2)
(defun float-digits (float) (%check-float float) 53)

(defun integer-decode-float (float)
  "The significand of FLOAT as an integer, its exponent and its sign, 1 or -1."
  (%check-float float)
  (let* ((high (%double-high-bits float))
         (low (%double-low-bits float))
         (biased (%fixnum-logand (%fixnum-shift high -20) 2047))
         (fraction (+ (ash (%fixnum-logand high 1048575) 32) low))
         (sign (if (zerop (%fixnum-logand high 2147483648)) 1 -1)))
    (cond ((and (zerop biased) (zerop fraction)) (values 0 0 sign))
          ((zerop biased) (values fraction -1074 sign))
          (t (values (+ fraction 4503599627370496) (- biased 1075) sign)))))

(defun float-precision (float)
  "The number of significant digits of FLOAT: 53, fewer for a subnormal, 0 for zero."
  (multiple-value-bind (significand exponent) (integer-decode-float float)
    (cond ((zerop significand) 0)
          ((= exponent -1074) (integer-length significand))
          (t 53))))

(defun decode-float (float)
  "The significand of FLOAT, a float in [1/2, 1), its exponent and its sign, 1.0
or -1.0."
  (multiple-value-bind (significand exponent sign) (integer-decode-float float)
    (if (zerop significand)
        (values (%double 0) 0 (%double sign))
        (let ((length (integer-length significand)))
          (values (%scale-double (%double significand) (- length))
                  (+ exponent length)
                  (%double sign))))))

(defun scale-float (float integer)
  "FLOAT times two to the power INTEGER."
  (%check-float float)
  (%check-integer integer)
  (%scale-double float integer))

(defun float-sign (float-1 &optional (float-2 (float 1 float-1)))
  "FLOAT-2's magnitude with the sign of FLOAT-1."
  (%check-float float-1)
  (* (%double-sign float-1) (abs (%check-float float-2))))

(defun %float-rounding (function number divisor)
  (multiple-value-bind (quotient remainder) (funcall function number divisor)
    (values (if (or (floatp number) (floatp divisor)) (float quotient (if (floatp number) number divisor))
                (float quotient))
            remainder)))
(defun ffloor (number &optional (divisor 1)) (%float-rounding #'floor number divisor))
(defun fceiling (number &optional (divisor 1)) (%float-rounding #'ceiling number divisor))
(defun ftruncate (number &optional (divisor 1)) (%float-rounding #'truncate number divisor))
(defun fround (number &optional (divisor 1)) (%float-rounding #'round number divisor))

(defconstant most-positive-double-float (%double-from-bits 2146435071 4294967295))
(defconstant least-positive-double-float (%double-from-bits 0 1))
(defconstant least-positive-normalized-double-float (%double-from-bits 1048576 0))
(defconstant most-negative-double-float (- most-positive-double-float))
(defconstant least-negative-double-float (- least-positive-double-float))
(defconstant least-negative-normalized-double-float (- least-positive-normalized-double-float))
(defconstant double-float-epsilon (%double-from-bits 1017118720 1)
  "2^-53 (1 + 2^-52), the least positive double E such that 1 + E is not 1.")
(defconstant double-float-negative-epsilon (%double-from-bits 1016070144 1)
  "2^-54 (1 + 2^-52), the least positive double E such that 1 - E is not 1.")

(defconstant most-positive-short-float most-positive-double-float)
(defconstant most-positive-single-float most-positive-double-float)
(defconstant most-positive-long-float most-positive-double-float)
(defconstant most-negative-short-float most-negative-double-float)
(defconstant most-negative-single-float most-negative-double-float)
(defconstant most-negative-long-float most-negative-double-float)
(defconstant least-positive-short-float least-positive-double-float)
(defconstant least-positive-single-float least-positive-double-float)
(defconstant least-positive-long-float least-positive-double-float)
(defconstant least-negative-short-float least-negative-double-float)
(defconstant least-negative-single-float least-negative-double-float)
(defconstant least-negative-long-float least-negative-double-float)
(defconstant least-positive-normalized-short-float least-positive-normalized-double-float)
(defconstant least-positive-normalized-single-float least-positive-normalized-double-float)
(defconstant least-positive-normalized-long-float least-positive-normalized-double-float)
(defconstant least-negative-normalized-short-float least-negative-normalized-double-float)
(defconstant least-negative-normalized-single-float least-negative-normalized-double-float)
(defconstant least-negative-normalized-long-float least-negative-normalized-double-float)
(defconstant short-float-epsilon double-float-epsilon)
(defconstant single-float-epsilon double-float-epsilon)
(defconstant long-float-epsilon double-float-epsilon)
(defconstant short-float-negative-epsilon double-float-negative-epsilon)
(defconstant single-float-negative-epsilon double-float-negative-epsilon)
(defconstant long-float-negative-epsilon double-float-negative-epsilon)

;;; The limits of the implementation. A call passes its number of arguments in
;;; an octet of its instruction, and the VLM's area of multiple values holds 64
;;; values.

(defconstant call-arguments-limit 255)
(defconstant lambda-parameters-limit 255)
(defconstant multiple-values-limit 64)

;;; Comparison of a float with a rational: the float is converted to a
;;; rational by RATIONAL and the two are compared exactly (CLHS 12.1.4.1). A
;;; fixnum below two to the power 53 converts to a double exactly, and is
;;; compared as a double.

(defun %exact-double-p (rational)
  "Whether RATIONAL converts to a double exactly, as a small fixnum does."
  (and (fixnump rational) (< -9007199254740992 rational 9007199254740992)))

(defun %compare-doubles (x y)
  (cond ((%double-less x y) -1) ((%double-less y x) 1) (t 0)))

(defun %compare2 (a b)
  "-1, 0 or 1 as the real A is less than, equal to or greater than the real B."
  (cond ((and (integerp a) (integerp b)) (%integer-compare a b))
        ((and (rationalp a) (rationalp b)) (%rational-compare a b))
        ((complexp a) (error 'type-error :datum a :expected-type 'real))
        ((complexp b) (error 'type-error :datum b :expected-type 'real))
        ((not (realp a)) (error 'type-error :datum a :expected-type 'real))
        ((not (realp b)) (error 'type-error :datum b :expected-type 'real))
        ((and (floatp a) (floatp b)) (%compare-doubles a b))
        ((or (not (%double-finite-p (if (floatp a) a b))) (%exact-double-p (if (floatp a) b a)))
         (%compare-doubles (%double a) (%double b)))
        (t (%rational-compare (rational a) (rational b)))))

;;; Symbols made by GENSYM. Their names need decimal numerals of integers of
;;; any size, so GENSYM is defined again here.

(defvar *gensym-counter* *gensym-counter*
  "The number that GENSYM appends to the name of the next symbol it makes.")

(defun %decimal-string (integer)
  "The decimal numeral of the non-negative INTEGER, whatever *PRINT-BASE* is."
  (if (zerop integer)
      "0"
      (let ((digits nil))
        (loop (when (zerop integer) (return))
              (multiple-value-bind (quotient remainder) (floor integer 10)
                (push (code-char (+ 48 remainder)) digits)
                (setq integer quotient)))
        (coerce digits 'string))))

(defun gensym (&optional (x "G"))
  "A fresh uninterned symbol whose name is the prefix X, G by default, and
*GENSYM-COUNTER*, which is then incremented; or, when X is a non-negative
integer, G and X, the counter unchanged (CLHS, GENSYM)."
  (unless (or (stringp x) (and (integerp x) (>= x 0)))
    (error 'type-error :datum x :expected-type '(or string unsigned-byte)))
  (if (integerp x)
      (make-symbol (concatenate 'string "G" (%decimal-string x)))
      (let ((counter *gensym-counter*))
        (unless (and (integerp counter) (>= counter 0))
          (error 'type-error :datum counter :expected-type 'unsigned-byte))
        (setq *gensym-counter* (+ counter 1))
        (make-symbol (concatenate 'string x (%decimal-string counter))))))

;;; Floating-point exceptions (plan decision 2.20). The operations of the VLM
;;; on double floats trap on overflow, underflow, division by zero and invalid
;;; operations, unless the bit of the exception is set in the trap enables of
;;; the VLM; the trap handler signals the condition of the exception.

(defun %float-trap-bits (traps)
  "The bits of the trap enables of the VLM that mask the exceptions TRAPS, a
list of :OVERFLOW, :UNDERFLOW, :DIVIDE-BY-ZERO and :INVALID."
  (let ((bits 0))
    (dolist (trap traps bits)
      (setq bits (logior bits (case trap
                                ((:overflow) 1)
                                ((:underflow) 2)
                                ((:divide-by-zero) 4)
                                ((:invalid) 8)
                                (t (error "~S is not a floating-point exception: ~
one of :OVERFLOW, :UNDERFLOW, :DIVIDE-BY-ZERO and :INVALID." trap))))))))

(defmacro with-float-traps-masked (traps &body body)
  "Evaluates BODY with the floating-point exceptions TRAPS masked, a list of
:OVERFLOW, :UNDERFLOW, :DIVIDE-BY-ZERO and :INVALID: an operation that
causes one of them returns the result of IEEE 754 for it, an infinity, a
zero or a NaN, and signals no error. The masks in effect before are restored
when BODY is left."
  (let ((previous (gensym "MASK")))
    `(let ((,previous (%float-trap-mask)))
       (unwind-protect
            (progn (%set-float-trap-mask (logior ,previous ,(%float-trap-bits traps)))
                   ,@body)
         (%set-float-trap-mask ,previous)))))
