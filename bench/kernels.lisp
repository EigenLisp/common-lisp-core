;;;; kernels.lisp
;;;; The numerical kernels on which the performance goal of EigenLisp is
;;;; judged (design-specification, plan, phase 3, compiler optimizations,
;;;; section 4, item 2): a dot product, the multiplication of matrices, a
;;;; stencil and a fast Fourier transform.
;;;;
;;;; Copyright (c) 2026 The EigenLisp Contributors. MIT License.
;;;;
;;;; Usage: build/eigenlisp build/core.image < bench/kernels.lisp, from the
;;;; root of this repository, after sbcl --script test/run.lisp. Build with the
;;;; environment variable EIGL_CODE set to "bytecode" to measure bytecode only,
;;;; and with EIGL_COMPILER set to "current" to measure the compiler of the
;;;; boot. The file is portable Common Lisp: on another implementation, load
;;;; it, as with sbcl --script bench/kernels.lisp. Each kernel runs three
;;;; times; the least time, in seconds, is printed as a property list. Each
;;;; kernel checks its result, and signals an error when the result is wrong,
;;;; so that only correct work is timed.

(defpackage :eigl-bench-kernels
  (:use :common-lisp))

(in-package :eigl-bench-kernels)

(declaim (optimize (speed 3) (safety 1) (debug 0)))

(deftype vector-of-doubles ()
  "A simple vector whose elements are double floats."
  '(simple-array double-float (*)))

(deftype matrix-of-doubles ()
  "A simple two-dimensional array whose elements are double floats."
  '(simple-array double-float (* *)))

(defun make-doubles (length function)
  "A vector of LENGTH doubles, the element of index I being the value of
FUNCTION of I."
  (let ((vector (make-array length :element-type 'double-float :initial-element 0d0)))
    (dotimes (index length vector)
      (setf (aref vector index) (funcall function index)))))

;;; Each kernel is set up by a function that returns two functions: RUN, the
;;; work that is timed, and CHECK, called once after the timing, which signals
;;; an error when the result of the work is wrong.

;;; Dot product

(defparameter *dot-length* 100000
  "The length of the vectors of the dot product.")

(defun dot (a b)
  "The dot product of the vectors of doubles A and B, of equal length."
  (declare (type vector-of-doubles a b))
  (let ((sum 0d0))
    (declare (type double-float sum))
    (dotimes (index (length a) sum)
      (setf sum (+ sum (* (aref a index) (aref b index)))))))

(defun setup-dot ()
  "The dot product of two vectors of *DOT-LENGTH* small integers as doubles,
checked against the same sum of integers, which every partial sum represents
exactly."
  (let* ((n *dot-length*)
         (a (make-doubles n (lambda (i) (float (mod i 7) 1d0))))
         (b (make-doubles n (lambda (i) (float (- (mod i 5) 2) 1d0))))
         (result 0d0))
    (values (lambda () (setf result (dot a b)))
            (lambda ()
              (let ((expected (loop for i below n sum (* (mod i 7) (- (mod i 5) 2)))))
                (unless (= result expected)
                  (error "The dot product is ~S, not ~S." result expected)))))))

;;; Multiplication of matrices

(defparameter *matrix-size* 30
  "The order of the square matrices multiplied.")

(defun matrix-multiply (a b c)
  "Stores in the matrix C the product of the square matrices A and B, of the
same order, by the triple loop in the order i, k, j."
  (declare (type matrix-of-doubles a b c))
  (let ((n (array-dimension a 0)))
    (dotimes (i n c)
      (dotimes (j n)
        (setf (aref c i j) 0d0))
      (dotimes (k n)
        (let ((a-ik (aref a i k)))
          (declare (type double-float a-ik))
          (dotimes (j n)
            (setf (aref c i j) (+ (aref c i j) (* a-ik (aref b k j))))))))))

(defun setup-matrix ()
  "The product of two matrices of order *MATRIX-SIZE* of small integers as
doubles, each row sum of which is checked against the same sum computed in
integers: the sum over j of C(i,j) is the sum over k of A(i,k) times the sum
over j of B(k,j)."
  (let* ((n *matrix-size*)
         (a (make-array (list n n) :element-type 'double-float :initial-element 0d0))
         (b (make-array (list n n) :element-type 'double-float :initial-element 0d0))
         (c (make-array (list n n) :element-type 'double-float :initial-element 0d0)))
    (flet ((a (i k) (- (mod (+ i k) 5) 2))
           (b (k j) (mod (+ (* 3 k) j) 4)))
      (dotimes (i n)
        (dotimes (j n)
          (setf (aref a i j) (float (a i j) 1d0)
                (aref b i j) (float (b i j) 1d0))))
      (values (lambda () (matrix-multiply a b c))
              (lambda ()
                (let ((b-sums (loop for k below n collect (loop for j below n sum (b k j)))))
                  (dotimes (i n)
                    (let ((expected (loop for k below n for b-sum in b-sums sum (* (a i k) b-sum)))
                          (result (loop for j below n sum (aref c i j))))
                      (unless (= result expected)
                        (error "Row ~D of the product sums to ~S, not ~S." i result expected))))))))))

;;; Stencil

(defparameter *grid-size* 50
  "The number of points on each side of the square grid of the stencil.")
(defparameter *sweeps* 10
  "The number of Jacobi sweeps of the stencil.")
(defparameter *stencil-checksum* 32944.8536567688d0
  "The sum of the grid after *SWEEPS* sweeps on a grid of *GRID-SIZE* points
on a side, as SBCL 2.2.9 computes it. Every operation of the sweeps is an IEEE
754 addition or a division by 4, in a fixed order, so the sum is the same on
every implementation whose doubles are those of IEEE 754.")

(defun jacobi-sweep (from to)
  "Stores in the grid TO the average of the four neighbours of each interior
point of the grid FROM, the five-point stencil of the Laplace equation."
  (declare (type matrix-of-doubles from to))
  (let ((n (array-dimension from 0)))
    (loop for i from 1 below (- n 1)
          do (loop for j from 1 below (- n 1)
                   do (setf (aref to i j)
                            (/ (+ (aref from (- i 1) j) (aref from (+ i 1) j)
                                  (aref from i (- j 1)) (aref from i (+ j 1)))
                               4d0))))
    to))

(defun reset-grid (grid)
  "Stores in GRID the function x + 2y on its boundary and 0 in its interior."
  (declare (type matrix-of-doubles grid))
  (let ((n (array-dimension grid 0)))
    (dotimes (i n grid)
      (dotimes (j n)
        (setf (aref grid i j)
              (if (or (= i 0) (= j 0) (= i (- n 1)) (= j (- n 1)))
                  (float (+ i (* 2 j)) 1d0)
                  0d0))))))

(defun setup-stencil ()
  "*SWEEPS* Jacobi sweeps on a grid whose boundary holds the function x + 2y
and whose interior starts at 0, checked against *STENCIL-CHECKSUM*, and for
having moved the interior toward x + 2y, the solution of the Laplace equation
with that boundary."
  (let* ((n *grid-size*)
         (grid-a (make-array (list n n) :element-type 'double-float :initial-element 0d0))
         (grid-b (make-array (list n n) :element-type 'double-float :initial-element 0d0))
         (result nil))
    (values (lambda ()
              (let ((from (reset-grid grid-a)) (to (reset-grid grid-b)))
                (dotimes (sweep *sweeps*)
                  (jacobi-sweep from to)
                  (rotatef from to))
                (setf result from)))
            (lambda ()
              (let ((sum (loop for i below n sum (loop for j below n sum (aref result i j))))
                    (error-before (loop for i from 1 below (- n 1)
                                        sum (loop for j from 1 below (- n 1) sum (+ i (* 2 j)))))
                    (error-after (loop for i from 1 below (- n 1)
                                       sum (loop for j from 1 below (- n 1)
                                                 sum (abs (- (aref result i j) (+ i (* 2 j))))))))
                (unless (< error-after error-before)
                  (error "The sweeps did not approach the solution: ~S, from ~S." error-after error-before))
                (unless (= sum *stencil-checksum*)
                  (error "The stencil's grid sums to ~S, not ~S." sum *stencil-checksum*)))))))

;;; Fast Fourier transform

(defparameter *fft-order* 12
  "The base-2 logarithm of the length of the transform.")

(defun fft (re im inverse)
  "Transforms in place the complex vector whose real parts are RE and whose
imaginary parts are IM, of a length that is a power of 2, by the iterative
radix-2 algorithm of Cooley and Tukey: forward, or, when INVERSE is true,
backward and divided by the length."
  (declare (type vector-of-doubles re im))
  (let* ((n (length re))
         (sign (if inverse 1d0 -1d0)))
    ;; Bit-reversal permutation.
    (let ((j 0))
      (dotimes (i n)
        (when (< i j)
          (rotatef (aref re i) (aref re j))
          (rotatef (aref im i) (aref im j)))
        (let ((bit (ash n -1)))
          (loop while (and (> bit 0) (logtest j bit))
                do (setf j (logxor j bit)
                         bit (ash bit -1)))
          (setf j (logior j bit)))))
    ;; Butterflies.
    (let ((half 1))
      (loop while (< half n)
            do (let ((angle (/ (* sign pi) half)))
                 (dotimes (k half)
                   (let ((w-re (cos (* angle k)))
                         (w-im (sin (* angle k))))
                     (declare (type double-float w-re w-im))
                     (loop for i from k below n by (* 2 half)
                           do (let* ((j (+ i half))
                                     (t-re (- (* w-re (aref re j)) (* w-im (aref im j))))
                                     (t-im (+ (* w-re (aref im j)) (* w-im (aref re j)))))
                                (declare (type double-float t-re t-im))
                                (setf (aref re j) (- (aref re i) t-re)
                                      (aref im j) (- (aref im i) t-im)
                                      (aref re i) (+ (aref re i) t-re)
                                      (aref im i) (+ (aref im i) t-im)))))))
               (setf half (* 2 half))))
    (when inverse
      (let ((scale (/ 1d0 n)))
        (dotimes (i n)
          (setf (aref re i) (* (aref re i) scale)
                (aref im i) (* (aref im i) scale)))))
    (values re im)))

(defun setup-fft ()
  "A transform of 2 to the *FFT-ORDER* complex values, forward and back,
checked to come back within a bound of rounding error; and, once, that the
forward transform of a unit impulse is 1 at every frequency."
  (let* ((n (ash 1 *fft-order*))
         (original-re (make-doubles n (lambda (i) (float (- (mod (* 37 i) 101) 50) 1d0))))
         (original-im (make-doubles n (lambda (i) (float (- (mod (* 53 i) 97) 48) 1d0))))
         (re (copy-seq original-re))
         (im (copy-seq original-im)))
    (values (lambda ()
              (fft re im nil)
              (fft re im t))
            (lambda ()
              ;; Every round trip adds its rounding error, so the bound is loose.
              (let ((worst (loop for i below n
                                 maximize (max (abs (- (aref re i) (aref original-re i)))
                                               (abs (- (aref im i) (aref original-im i)))))))
                (unless (< worst 1d-6)
                  (error "The transform came back with an error of ~S." worst)))
              (let ((impulse-re (make-doubles n (lambda (i) (if (= i 0) 1d0 0d0))))
                    (impulse-im (make-doubles n (lambda (i) (declare (ignore i)) 0d0))))
                (fft impulse-re impulse-im nil)
                (unless (every (lambda (x y) (and (= x 1d0) (= y 0d0))) impulse-re impulse-im)
                  (error "The transform of a unit impulse is not 1 at every frequency.")))))))

;;; Timing

(defparameter *least-time* 0.5d0
  "The least real time, in seconds, of one measurement: the work is repeated
until it has run for that long.")

(defun bench-time (setup)
  "The least time, in seconds, of one run of the work that SETUP sets up, of
three measurements, each of which repeats the work until it has run for
*LEAST-TIME* seconds; then checks the result of the work."
  (multiple-value-bind (run check) (funcall setup)
    (prog1 (loop repeat 3
                 minimize (let ((start (get-internal-real-time)) (count 0) (elapsed 0d0))
                            (loop (funcall run)
                                  (incf count)
                                  (setf elapsed (/ (- (get-internal-real-time) start)
                                                   (float internal-time-units-per-second 1d0)))
                                  (when (>= elapsed *least-time*) (return)))
                            (/ elapsed count)))
      (funcall check))))

(print (list :dot (bench-time #'setup-dot)
             :matrix (bench-time #'setup-matrix)
             :stencil (bench-time #'setup-stencil)
             :fft (bench-time #'setup-fft)))
