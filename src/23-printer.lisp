;;;; 23-printer.lisp
;;;; The printing of symbols under the case of the current readtable and
;;;; *PRINT-CASE* (CLHS 22.1.3.3.2).
;;;;
;;;; Copyright (c) 2026 The EigenLisp Contributors. MIT License.
;;;;
;;;; 07-printer.lisp prints symbol names as they are, and escapes every name
;;;; with a lower-case character. This file redefines that printing so that a
;;;; name printed with escapes reads back as the same symbol under the case of
;;;; *READTABLE*, or of the standard readtable when *PRINT-READABLY* is true (plan
;;;; decision 2.19), and the case of its characters follows *PRINT-CASE* where
;;;; the standard says it does.

(defun %case-escape-p (character readtable-case)
  "Whether CHARACTER in a symbol name would change when read under
READTABLE-CASE, so that the name must be escaped."
  (case readtable-case
    ((:upcase) (lower-case-p character))
    ((:downcase) (upper-case-p character))
    (t nil)))

(defun %printing-readtable-case ()
  "The readtable case that symbols are printed under: :UPCASE, that of the
standard readtable, when *PRINT-READABLY* is true, and otherwise that of
*READTABLE* (plan decision 2.19)."
  (if *print-readably* :upcase (readtable-case *readtable*)))

(defun %symbol-name-needs-escape-p (name)
  "Whether NAME, printed without escapes, would not read back as NAME, with
*READ-BASE* bound to *PRINT-BASE* (CLHS 22.1.3.3; plan decision 2.19)."
  (let ((readtable-case (%printing-readtable-case)))
    (or (= (length name) 0)
        (%parse-number name *print-base*)
        (every (lambda (c) (char= c #\.)) name)
        (some (lambda (c)
                (or (%case-escape-p c readtable-case)
                    (member (char-code c) '(32 9 10 13 40 41 39 96 44 34 59 124 92 58))))
              name))))

(defun %apply-print-case (name affected-p)
  "NAME with each character that satisfies AFFECTED-P in the case of
*PRINT-CASE*; under :CAPITALIZE, upper case at the start of each word of
alphanumeric characters, lower case elsewhere."
  (let ((result (copy-seq name)))
    (dotimes (i (length name) result)
      (let ((c (char name i)))
        (when (funcall affected-p c)
          (setf (char result i)
                (case *print-case*
                  ((:downcase) (char-downcase c))
                  ((:capitalize)
                   (if (or (= i 0) (not (alphanumericp (char name (- i 1)))))
                       (char-upcase c)
                       (char-downcase c)))
                  (t (char-upcase c)))))))))

(defun %printed-symbol-name (name)
  "NAME as it is printed without vertical bars, under the case of the readtable
that symbols are printed under and *PRINT-CASE*."
  (case (%printing-readtable-case)
    ((:upcase) (%apply-print-case name #'upper-case-p))
    ((:downcase) (%apply-print-case name #'lower-case-p))
    ((:invert)
     (cond ((notany #'lower-case-p name) (string-downcase name))
           ((notany #'upper-case-p name) (string-upcase name))
           (t name)))
    (t name)))

(defun %write-symbol-name (name stream)
  "Writes the symbol name NAME to STREAM, with vertical bars when
*PRINT-ESCAPE* is true and it needs them."
  (if (and (or *print-escape* *print-readably*) (%symbol-name-needs-escape-p name))
      (progn (write-char #\| stream)
             (dotimes (i (length name))
               (let ((c (char name i)))
                 (when (member c '(#\| #\\)) (write-char #\\ stream))
                 (write-char c stream)))
             (write-char #\| stream))
      (write-string (%printed-symbol-name name) stream)))
