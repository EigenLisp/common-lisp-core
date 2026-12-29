;;;; workloads.lisp
;;;; The workloads that measure the speed of EigenLisp Core, natively and in
;;;; bytecode.
;;;;
;;;; Copyright (c) 2026 The EigenLisp Contributors. MIT License.
;;;;
;;;; Usage: build/eigenlisp build/core.image < bench/workloads.lisp, from the
;;;; root of this repository, after sbcl --script test/run.lisp. Build with the
;;;; environment variable EIGL_CODE set to "bytecode" to measure bytecode only.
;;;; Each workload runs three times; the least time, in seconds, is printed as
;;;; a property list. The random state is the fixed initial one, so every run
;;;; performs the same work.

(in-package :eigenlisp-system)

(defun bench-bit-ior ()
  "Takes the bitwise inclusive or of 200 pairs of random bit vectors with
BIT-IOR, and checks each result element by element with EVERY."
  (loop for size = (random 100)
        for twos = (make-list size :initial-element 2)
        for vector-a = (map 'bit-vector #'random twos)
        for vector-b = (map 'bit-vector #'random twos)
        for result = (bit-ior vector-a vector-b)
        repeat 200
        unless (and (= (length result) size)
                    (every (lambda (a b c) (= a (logand 1 (logior b c))))
                           result vector-a vector-b))
          collect size))

(defun bench-bignum-abs ()
  "Takes ABS of 30 random ratios of integers of about 210 bits."
  (let ((bound (ash 1 210)))
    (dotimes (index 30)
      (let* ((numerator (- (random (* 2 bound)) bound))
             (denominator (- (random (* 2 bound)) bound)))
        (abs (/ numerator (if (zerop denominator) 1 denominator)))))))

(defun bench-format-f ()
  "Prints a float with ~F under 300 padding characters, given in the control
string and as a parameter, and compares the two."
  (loop for code from 0 below 300
        for padding = (code-char code)
        for control = (and padding (format nil "~~,,,,'~cf" padding))
        for in-control = (and padding (ignore-errors (format nil control 2312.9817)))
        for as-parameter = (and padding (format nil "~,,,,vf" padding 2312.9817))
        unless (equal in-control as-parameter)
          collect code))

(defun bench-fibonacci (n)
  "The Nth Fibonacci number, computed by doubly recursive calls."
  (if (< n 2)
      n
      (+ (bench-fibonacci (- n 1)) (bench-fibonacci (- n 2)))))

(defun bench-calls ()
  "Computes the 25th Fibonacci number by about 250,000 calls."
  (bench-fibonacci 25))

(defun bench-time (function)
  "The least real time, in seconds, of three calls of FUNCTION."
  (loop repeat 3
        minimize (let ((start (get-internal-real-time)))
                   (funcall function)
                   (/ (- (get-internal-real-time) start)
                      (float internal-time-units-per-second 1d0)))))

(print (list :bit-ior (bench-time #'bench-bit-ior)
             :bignum-abs (bench-time #'bench-bignum-abs)
             :format-f (bench-time #'bench-format-f)
             :calls (bench-time #'bench-calls)))
