;;;; self-compile-2.lisp
;;;; The second part of the self-compilation test: compiles the compiler three
;;;; times, each time with the compiler of the time before, and checks that the
;;;; second and third compilations produce the same code.
;;;;
;;;; Copyright (c) 2026 The EigenLisp Contributors. MIT License.

;;; The names of the functions that the source defines.
(defun defined-names (forms)
  "The names of the functions that the DEFUN forms among FORMS define."
  (cond ((null forms) nil)
        ((and (consp (car forms)) (eq (car (car forms)) 'defun))
         (cons (cadr (car forms)) (defined-names (cdr forms))))
        (t (defined-names (cdr forms)))))

;;; The signature of a code object: its octets and the signatures of its
;;; constants, so that code objects compare with EQUAL.
(defun code-octets (code index count)
  "The list of the octets of the code object CODE from INDEX below COUNT."
  (if (= index count) nil (cons (%raw-ref8 code index) (code-octets code (+ index 1) count))))
(defun code-signature (code)
  "The signature of the code object CODE: its octets, and its constants, of
which each code object is replaced by its own signature."
  (list (code-octets code 0 (%object-ref code 1))
        (mapcar (lambda (constant)
                  (if (and (not (consp constant)) (not (fixnump constant)) (not (null constant))
                           (= (%widetag-of constant) 79))
                      (code-signature constant)
                      constant))
                (vector-list (%object-ref code 0)))))
(defun vector-list (vector)
  "The list of the elements of VECTOR, whose length is its first slot."
  (%vector-list vector 0 (%object-ref vector 0)))
(defun %vector-list (vector index count)
  "The list of the elements of VECTOR from INDEX below COUNT."
  (if (= index count) nil (cons (%object-ref vector (+ index 1)) (%vector-list vector (+ index 1) count))))

(defun signatures (names)
  "For each function name in NAMES, a list of the name and the signature of the
code of its function."
  (mapcar (lambda (name)
            (let ((function (%object-ref name 2)))
              (list name (code-signature (%object-ref function 0)))))
          names))

(defun compile-source (stage)
  "Compile the forms of *SOURCE* with the compiler now in effect, reporting the
number STAGE on the standard output, and return the signatures of the functions
that they define."
  (%write-string 1 "stage ") (%write-fixnum 1 stage) (%newline 1)
  (dolist (form *source*) (compile-toplevel form))
  (signatures (defined-names *source*)))

(setq *stage-1* (compile-source 1))
(setq *stage-2* (compile-source 2))
(setq *stage-3* (compile-source 3))

(defun report-differences (a b)
  "Report on the standard output the name of each function whose signature in
the list A differs from that in the list B, and return their number."
  (cond ((null a) 0)
        ((equal (car a) (car b)) (report-differences (cdr a) (cdr b)))
        (t (%write-string 1 "differs: ") (%write-object 1 (car (car a))) (%newline 1)
           (+ 1 (report-differences (cdr a) (cdr b))))))

(%write-string 1 "functions: ") (%write-fixnum 1 (length *stage-3*)) (%newline 1)
(%write-string 1 "stage 1 and 2: ") (%write-fixnum 1 (report-differences *stage-1* *stage-2*)) (%write-string 1 " differ") (%newline 1)
(%write-string 1 "stage 2 and 3: ") (%write-fixnum 1 (report-differences *stage-2* *stage-3*)) (%write-string 1 " differ") (%newline 1)
(%halt (if (equal *stage-2* *stage-3*) 0 1))
