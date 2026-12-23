;;;; 06-reader.lisp
;;;; The reader of Core.
;;;;
;;;; Copyright (c) 2026 The EigenLisp Contributors. MIT License.
;;;;
;;;; The reader reads the standard syntax, with the readtable case :UPCASE:
;;;; lists and dotted lists, quote, backquote (without nesting), strings,
;;;; integers and ratios in *READ-BASE* and in the radixes of #X, #O and #B, decimal floats
;;;; (read as double floats), symbols with package prefixes and escapes,
;;;; comments, and the dispatching macros #', #\, #(, #*, #|, #:, #., #A, #C, #+ and #-.
;;;; Complex numbers, arrays of other ranks and readtables are not yet part of
;;;; Core.
;;;;
;;;; Input is read from the standard input, decoded as UTF-8, through the
;;;; buffer of the seed, or from a string. The last form of this file makes
;;;; packages of the symbols of the seed and replaces the reader of the seed.

(defvar *read-base* 10)
(defvar *read-eval* t)
(defvar *read-suppress* nil
  "When true, the reader reads tokens and dispatching macros as NIL (CLHS,
*READ-SUPPRESS*).")
(defvar *features*
  (list :eigenlisp :common-lisp :ansi-cl :x86-64 (if (= (%os-host-system) 1) :windows :linux) :64-bit)
  "The features of this implementation, as keywords.")

;;; The source of characters: :STANDARD-INPUT, or a cons of a string and the
;;; index of the next character.
(defvar *reader-source* :standard-input)
;;; Characters put back, most recent first.
(defvar *reader-pushback* nil)

(defun %read-utf-8-continuation (code count)
  (if (= count 0)
      code
      (%read-utf-8-continuation (logior (ash code 6) (logand (%read-octet) 63)) (- count 1))))

;;; The code of the next character of the source, or -1 at its end.
(defun %reader-next-code ()
  (cond (*reader-pushback* (pop *reader-pushback*))
        ((consp *reader-source*)
         (let ((string (car *reader-source*)) (index (cdr *reader-source*)))
           (if (>= index (length string))
               -1
               (progn (setf (cdr *reader-source*) (+ index 1))
                      (char-code (char string index))))))
        (t (let ((octet (%read-octet)))
             (cond ((< octet 128) octet)
                   ((< octet 224) (%read-utf-8-continuation (logand octet 31) 1))
                   ((< octet 240) (%read-utf-8-continuation (logand octet 15) 2))
                   (t (%read-utf-8-continuation (logand octet 7) 3)))))))
(defun %reader-unread-code (code) (push code *reader-pushback*))
(defun %reader-peek-code ()
  (let ((code (%reader-next-code))) (%reader-unread-code code) code))

;;; U+FEFF, the byte-order mark that begins files written by some programs of
;;; Windows, is read as whitespace.
(defun %whitespace-code-p (code) (member code '(32 9 10 13 12 65279)))
(defun %terminating-code-p (code) (member code '(40 41 39 96 44 34 59)))
(defun %delimiter-code-p (code)
  (or (= code -1) (%whitespace-code-p code) (%terminating-code-p code)))

(defun %reader-error (message &optional object)
  (error (concatenate 'string "Reader error: " message) object))

;;; The marker returned for a closing parenthesis, and for a form that reads as
;;; nothing (a comment or a feature expression that is false).
(defvar *close-marker* (list :close))
(defvar *nothing-marker* (list :nothing))

(defun %skip-to-line-end ()
  (loop (let ((code (%reader-next-code)))
          (when (or (= code -1) (= code 10)) (return)))))

(defun %skip-block-comment ()
  (let ((depth 1) (previous 0))
    (loop (let ((code (%reader-next-code)))
            (cond ((= code -1) (%reader-error "end of input in a block comment"))
                  ((and (= previous 124) (= code 35)) (setq depth (- depth 1)) (setq code 0))
                  ((and (= previous 35) (= code 124)) (setq depth (+ depth 1)) (setq code 0)))
            (when (= depth 0) (return))
            (setq previous code)))))

;;; Reads an object, or returns a marker. EOF is returned at the end of the
;;; source.
(defun %read-object (eof)
  (let ((code (%reader-next-code)))
    (cond ((= code -1) eof)
          ((%whitespace-code-p code) (%read-object eof))
          ((= code 59) (%skip-to-line-end) *nothing-marker*)
          ((= code 40) (%read-list))
          ((= code 41) *close-marker*)
          ((= code 39) (list 'quote (%read-required)))
          ((= code 96) (list 'quasiquote (%read-required)))
          ((= code 44)
           (if (= (%reader-peek-code) 64)
               (progn (%reader-next-code) (list 'unquote-splicing (%read-required)))
               (list 'unquote (%read-required))))
          ((= code 34) (%read-string))
          ((= code 35) (%read-dispatch))
          (t (%reader-unread-code code) (%read-token-object)))))

;;; Reads an object, skipping comments; signals an error at the end of input.
(defun %read-required ()
  (let ((object (%read-object *close-marker*)))
    (cond ((eq object *nothing-marker*) (%read-required))
          ((eq object *close-marker*) (%reader-error "unexpected close or end of input"))
          (t object))))

(defun %read-list ()
  (let ((items nil))
    (loop (let ((object (%read-object nil)))
            (cond ((eq object *close-marker*) (return (nreverse items)))
                  ((eq object *nothing-marker*))
                  ((eq object '%dot)
                   (let ((tail (%read-required)))
                     (loop (let ((close (%read-object nil)))
                             (cond ((eq close *close-marker*) (return))
                                   ((eq close *nothing-marker*))
                                   (t (%reader-error "more than one object after a dot")))))
                     (return (revappend items tail))))
                  ((null object)
                   (if (= (%reader-peek-code) -1)
                       (%reader-error "end of input in a list")
                       (push nil items)))
                  (t (push object items)))))))

(defun %read-string ()
  (let ((codes nil))
    (loop (let ((code (%reader-next-code)))
            (cond ((= code -1) (%reader-error "end of input in a string"))
                  ((= code 34) (return (map 'string #'code-char (nreverse codes))))
                  ((= code 92) (push (%reader-next-code) codes))
                  (t (push code codes)))))))

;;; Tokens

;;; Reads a token; returns its characters as a list of (code . escaped) and
;;; whether any character was escaped. The first character may be given.
(defun %read-token ()
  (let ((characters nil) (escaped nil))
    (loop (let ((code (%reader-next-code)))
            (cond ((%delimiter-code-p code)
                   ;; Whitespace that ends a token is consumed with it.
                   (unless (%whitespace-code-p code) (%reader-unread-code code))
                   (return (values (nreverse characters) escaped)))
                  ((= code 92)
                   (setq escaped t)
                   (push (cons (%reader-next-code) t) characters))
                  ((= code 124)
                   (setq escaped t)
                   (loop (let ((code (%reader-next-code)))
                           (cond ((= code -1) (%reader-error "end of input in a symbol"))
                                 ((= code 124) (return))
                                 ((= code 92) (push (cons (%reader-next-code) t) characters))
                                 (t (push (cons code t) characters))))))
                  (t (push (cons code nil) characters)))))))

(defun %token-string (characters)
  (map 'string (lambda (c) (if (cdr c) (code-char (car c)) (char-upcase (code-char (car c)))))
       characters))

(defun %read-token-object ()
  (multiple-value-bind (characters escaped) (%read-token)
    (let ((string (%token-string characters)))
      (cond ((and *read-suppress* (not escaped) (string= string ".")) '%dot)
            (*read-suppress* nil)
            ((and (not escaped) (string= string ".")) '%dot)
            ((and (not escaped) (%parse-number string *read-base*)))
            (t (%token-symbol characters))))))

;;; The symbol of a token, with its package prefix.
(defun %token-symbol (characters)
  (let ((colon (position-if (lambda (c) (and (= (car c) 58) (not (cdr c)))) characters)))
    (cond ((null colon) (values (intern (%token-string characters) *package*)))
          ((= colon 0) (values (intern (%token-string (cdr characters)) *keyword-package*)))
          (t (let* ((package-name (%token-string (subseq characters 0 colon)))
                    (package (or (find-package package-name)
                                 (%reader-error "no package named" package-name)))
                    (internal (and (< (+ colon 1) (length characters))
                                   (= (car (nth (+ colon 1) characters)) 58)))
                    (name (%token-string (nthcdr (if internal (+ colon 2) (+ colon 1)) characters))))
               (if internal
                   (values (intern name package))
                   (multiple-value-bind (symbol status) (find-symbol name package)
                     (if (eq status :external)
                         symbol
                         (%reader-error "not an external symbol" (list package-name name))))))))))

;;; Numbers

(defun %digit-list (string start end radix)
  "The weights of the characters of STRING from START to END as digits in
RADIX, or NIL when one is not a digit."
  (let ((weights nil))
    (do ((i start (+ i 1)))
        ((>= i end) (nreverse weights))
      (let ((weight (digit-char-p (char string i) radix)))
        (if weight (push weight weights) (return nil))))))

(defun %digits-value (weights radix)
  (let ((value 0)) (dolist (w weights value) (setq value (+ (* value radix) w)))))

;;; The number that STRING denotes, or NIL.
(defun %parse-number (string radix)
  (let* ((length (length string))
         (sign (if (and (> length 0) (char= (char string 0) #\-)) -1 1))
         (start (if (and (> length 0) (member (char string 0) '(#\+ #\-))) 1 0)))
    (when (>= start length) (return-from %parse-number nil))
    ;; An integer in RADIX, or in decimal with a trailing decimal point.
    (let* ((end (if (char= (char string (- length 1)) #\.) (- length 1) length))
           (integer-radix (if (< end length) 10 radix))
           (weights (and (> end start) (%digit-list string start end integer-radix))))
      (when weights (return-from %parse-number (* sign (%digits-value weights integer-radix)))))
    ;; A ratio: digits in RADIX, a slash, and digits (CLHS 2.3.2.1.2).
    (let ((slash (position #\/ string)))
      (when (and slash (> slash start) (< (+ slash 1) length))
        (let ((numerator (%digit-list string start slash radix))
              (denominator (%digit-list string (+ slash 1) length radix)))
          (when (and numerator denominator)
            (return-from %parse-number
              (/ (* sign (%digits-value numerator radix)) (%digits-value denominator radix)))))))
    (%parse-float string start length sign)))

(defun %exponent-marker-p (character) (find (char-upcase character) "EDFSL"))

;;; A decimal float: digits, an optional point and fraction, an optional
;;; exponent; at least one digit, and a point or an exponent.
(defun %parse-float (string start end sign)
  (let* ((marker (position-if #'%exponent-marker-p string :start start))
         (mantissa-end (or marker end))
         (point (position #\. string :start start :end mantissa-end))
         (integer-part (%digit-list string start (or point mantissa-end) 10))
         (fraction-part (if point (%digit-list string (+ point 1) mantissa-end 10) nil))
         (exponent 0))
    (when (and point (< (+ point 1) mantissa-end) (null fraction-part)) (return-from %parse-float nil))
    (when (and (> (or point mantissa-end) start) (null integer-part)) (return-from %parse-float nil))
    (when (and (null integer-part) (null fraction-part)) (return-from %parse-float nil))
    (when (and (null point) (null marker)) (return-from %parse-float nil))
    (when marker
      (let* ((exponent-start (+ marker 1))
             (exponent-sign (if (and (< exponent-start end) (char= (char string exponent-start) #\-)) -1 1))
             (digits-start (if (and (< exponent-start end)
                                    (member (char string exponent-start) '(#\+ #\-)))
                               (+ exponent-start 1)
                               exponent-start))
             (weights (and (< digits-start end) (%digit-list string digits-start end 10))))
        (unless weights (return-from %parse-float nil))
        (setq exponent (* exponent-sign (%digits-value weights 10)))))
    (let ((value (%decimal-to-double (%digits-value (append integer-part fraction-part) 10)
                                     (- exponent (length fraction-part)))))
      (if (< sign 0) (- value) value))))

;;; The double nearest MANTISSA times ten to the power EXPONENT, rounded to
;;; nearest, ties to even; the result is assumed to be a normal double.
(defun %decimal-to-double (mantissa exponent)
  (cond ((= mantissa 0) (float 0))
        ((>= exponent 0) (%integer-to-double (* mantissa (expt 10 exponent)) 0))
        (t (let* ((divisor (expt 10 (- exponent)))
                  (shift (max 0 (+ 55 (- (integer-length divisor) (integer-length mantissa))))))
             (multiple-value-bind (quotient remainder) (floor (ash mantissa shift) divisor)
               ;; The remainder is folded into a sticky bit below the quotient.
               (%integer-to-double (+ (* 2 quotient) (if (zerop remainder) 0 1))
                                   (- (+ shift 1))))))))

(defun integer-length (integer)
  "The number of bits needed to represent INTEGER in two's complement, without
the sign."
  (let ((n (if (minusp integer) (- -1 integer) integer)) (bits 0))
    (loop (when (zerop n) (return bits))
          (setq n (ash n -1))
          (setq bits (+ bits 1)))))

;;; The double nearest N times two to the power SCALE, for a positive integer
;;; N, rounded to nearest, ties to even.
(defun %integer-to-double (n scale)
  (let* ((length (integer-length n))
         (excess (- length 53)))
    (when (> excess 0)
      (let* ((kept (ash n (- excess)))
             (dropped (- n (ash kept excess)))
             (half (ash 1 (- excess 1))))
        (setq n (if (or (> dropped half) (and (= dropped half) (oddp kept))) (+ kept 1) kept))
        (setq scale (+ scale excess))
        (when (= (integer-length n) 54) (setq n (ash n -1)) (setq scale (+ scale 1)))))
    ;; N has at most 53 bits: place its leading bit as the hidden bit.
    (let* ((length (integer-length n))
           (mantissa (ash n (- 53 length)))
           (biased (+ 1075 scale (- length 53))))
      (%double-from-bits (logior (ash biased 20) (logand (ash mantissa -32) 1048575))
                         (logand mantissa 4294967295)))))

;;; Dispatching macros

(defvar *character-names*
  '(("SPACE" . 32) ("NEWLINE" . 10) ("TAB" . 9) ("RETURN" . 13) ("LINEFEED" . 10)
    ("PAGE" . 12) ("BACKSPACE" . 8) ("RUBOUT" . 127) ("NUL" . 0) ("NULL" . 0) ("ESCAPE" . 27)))

(defun %read-character-literal ()
  ;; The first character is taken as it is, even a delimiter.
  (let ((first (%reader-next-code)))
    (if (%delimiter-code-p (%reader-peek-code))
        (code-char first)
        (progn (%reader-unread-code first) (%read-character-name)))))

(defun %read-character-name ()
  (multiple-value-bind (characters escaped) (%read-token)
    (cond ((null (cdr characters)) (code-char (car (car characters))))
          (t (let* ((name (%token-string characters))
                    (entry (assoc name *character-names* :test #'string-equal)))
               (cond (entry (code-char (cdr entry)))
                     ((and (char-equal (char name 0) #\U) (%parse-number (subseq name 1) 16))
                      (code-char (%parse-number (subseq name 1) 16)))
                     (t (%reader-error "unknown character name" name))))))))

(defun %feature-true-p (expression)
  (cond ((symbolp expression) (member expression *features*))
        ((eq (car expression) :and) (every #'%feature-true-p (cdr expression)))
        ((eq (car expression) :or) (some #'%feature-true-p (cdr expression)))
        ((eq (car expression) :not) (not (%feature-true-p (cadr expression))))
        (t (%reader-error "bad feature expression" expression))))

(defun %read-feature-expression ()
  (let ((*package* *keyword-package*) (*read-suppress* nil)) (%read-required)))

;;; Further dispatching macros: pairs of a character, in upper case, and a
;;; function of the numeric argument.
(defvar *extra-dispatch-macros* nil)

;;; Reads the object of the dispatching macro CHARACTER while *READ-SUPPRESS* is
;;; true, and returns NIL: #\\ reads a character, even a delimiter, and the rest
;;; of a token; #* reads a token; ## is complete; the other
;;; characters, such as #', #(, #., #P, #S, #C, #A and #=, are followed by an
;;; object.
(defun %read-suppressed-dispatch (character)
  (cond ((char= character #\\)
         (%reader-next-code)
         (unless (%delimiter-code-p (%reader-peek-code)) (%read-token))
         nil)
        ((char= character #\*) (%read-token) nil)
        ((char= character #\#) nil)
        ((char= character #\() (%read-list) nil)
        (t (%read-required) nil)))

(defun %read-dispatch ()
  (let ((code (%reader-next-code)) (argument nil))
    (loop (let ((weight (and (>= code 48) (<= code 57) (- code 48))))
            (unless weight (return))
            (setq argument (+ (* 10 (or argument 0)) weight))
            (setq code (%reader-next-code))))
    (let ((character (char-upcase (code-char code))))
      (cond ((and *read-suppress* (not (member character '(#\| #\+ #\-))))
             (%read-suppressed-dispatch character))
            ((char= character #\') (list 'function (%read-required)))
            ((char= character #\\) (%read-character-literal))
            ((char= character #\() (coerce (%read-list) 'vector))
            ((char= character #\*)
             ;; A bit vector; with an argument N, of N bits, the last repeated
             ;; (CLHS 2.4.8.4).
             (let* ((text (if (%delimiter-code-p (%reader-peek-code)) "" (%token-string (%read-token))))
                    (count (length text)))
               (unless (every (lambda (c) (member c '(#\0 #\1))) text)
                 (%reader-error "#* requires bits" text))
               (when (and argument (or (> count argument) (and (> argument 0) (= count 0))))
                 (%reader-error "#* has the wrong number of bits for its argument" argument))
               (let ((bits (make-array (or argument count) :element-type 'bit)))
                 (dotimes (i (length bits) bits)
                   (setf (aref bits i) (if (char= (char text (min i (- count 1))) #\1) 1 0))))))
            ((char= character #\A)
             ;; An array of rank ARGUMENT from nested sequences (CLHS 2.4.8.12).
             (unless argument (%reader-error "#A requires a rank" character))
             (let* ((contents (%read-required))
                    (dimensions (let ((dimensions nil) (level contents))
                                  (dotimes (i argument (nreverse dimensions))
                                    (unless (or (listp level) (vectorp level))
                                      (%reader-error "#A contents do not have the rank" argument))
                                    (push (length level) dimensions)
                                    (setq level (if (plusp (length level)) (elt level 0) nil))))))
               (make-array dimensions :initial-contents contents)))
            ((char= character #\C)
             ;; A list of two reals, the real and imaginary parts (CLHS 2.4.8.11).
             (let ((parts (%read-required)))
               (unless (and (consp parts) (consp (cdr parts)) (null (cddr parts))
                            (realp (car parts)) (realp (cadr parts)))
                 (%reader-error "#C requires a list of two reals" parts))
               (complex (car parts) (cadr parts))))
            ((char= character #\|) (%skip-block-comment) *nothing-marker*)
            ((char= character #\:)
             (multiple-value-bind (characters escaped) (%read-token)
               (make-symbol (%token-string characters))))
            ((char= character #\.)
             (if *read-eval*
                 (eval-compiled (%read-required))
                 (%reader-error "*READ-EVAL* is false")))
            ((member character '(#\X #\O #\B))
             (let ((radix (cdr (assoc character '((#\X . 16) (#\O . 8) (#\B . 2))))))
               (multiple-value-bind (characters escaped) (%read-token)
                 (or (%parse-number (%token-string characters) radix)
                     (%reader-error "not a number in the radix" radix)))))
            ((member character '(#\+ #\-))
             ;; The feature expression is read as keywords, and a form that is
             ;; skipped is read with *READ-SUPPRESS* true (CLHS 2.4.8.17).
             ;; Within a skipped form both are read suppressed.
             (if *read-suppress*
                 (progn (%read-required) (%read-required) *nothing-marker*)
                 (let ((feature (%read-feature-expression)))
                   (if (eq (not (%feature-true-p feature)) (char= character #\+))
                       (let ((*read-suppress* t)) (%read-required) *nothing-marker*)
                       (%read-required)))))
            (t (let ((function (cdr (assoc character *extra-dispatch-macros*))))
                 (if function
                     (funcall function argument)
                     (%reader-error "unsupported dispatching macro character" character))))))))

;;; The reader of Core

(defun %read-from-source (eof-error-p eof-value)
  (let ((eof (list :eof)))
    (loop (let ((object (%read-object eof)))
            (cond ((eq object eof)
                   (if eof-error-p (%reader-error "end of input") (return eof-value)))
                  ((eq object *nothing-marker*))
                  ((eq object *close-marker*) (%reader-error "unexpected close parenthesis"))
                  ((eq object '%dot) (%reader-error "dot outside a list"))
                  (t (return object)))))))

(defun %core-read (&optional stream (eof-error-p t) eof-value recursive-p)
  "Reads an object from the standard input."
  (%read-from-source eof-error-p eof-value))

(defun read-from-string (string &optional (eof-error-p t) eof-value &key (start 0) end)
  "Reads an object from STRING; returns it and the index of the first character
not read."
  (let ((*reader-source* (cons (subseq string start end) 0))
        (*reader-pushback* nil))
    (let ((object (%read-from-source eof-error-p eof-value)))
      (values object (+ start (- (cdr *reader-source*) (length *reader-pushback*)))))))

(defun parse-integer (string &key (start 0) end (radix 10) junk-allowed)
  (let* ((text (string-trim (list (code-char 32) (code-char 9) (code-char 10)) (subseq string start end)))
         (sign (if (and (> (length text) 0) (char= (char text 0) #\-)) -1 1))
         (digits (if (and (> (length text) 0) (member (char text 0) '(#\+ #\-))) (subseq text 1) text))
         (weights (and (> (length digits) 0) (%digit-list digits 0 (length digits) radix))))
    (cond (weights (values (* sign (%digits-value weights radix)) (or end (length string))))
          (junk-allowed (values nil start))
          (t (error "Not an integer:" string)))))

;;; The reader of Core takes over: the symbols of the seed are given packages,
;;; keywords are made from them, and every form read from now on is read by
;;; %CORE-READ.
(progn
  (%initialize-packages)
  (fset 'intern #'%intern-in-package)
  (fset '%keywordp #'keywordp)
  (fset '%make-keyword (lambda (name) (values (intern name *keyword-package*))))
  (fset 'read #'%core-read))
