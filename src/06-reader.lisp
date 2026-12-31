;;;; 06-reader.lisp
;;;; The reader of Core.
;;;;
;;;; Copyright (c) 2026 The EigenLisp Contributors. MIT License.
;;;;
;;;; The reader reads through the current readtable, *READTABLE*, whose case
;;;; it applies. The standard readtable gives the standard syntax: lists and
;;;; dotted lists, quote, backquote, strings, integers and
;;;; ratios in *READ-BASE*, decimal floats (read as double floats), symbols
;;;; with package prefixes and escapes, comments, and the dispatching macros
;;;; #', #\, #(, #*, #|, #:, #., #A, #B, #C, #O, #R, #S, #X, #=, ##, #+ and #-;
;;;; 13-files.lisp adds #P.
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
  (append (list :eigenlisp :common-lisp :ansi-cl :x86-64)
          ;; :UNIX names the family of the host, as in SBCL, Clozure CL and
          ;; ECL, for programs that test for it, such as UIOP.
          (if (= (%os-host-system) 1) (list :windows) (list :unix :linux))
          (list :64-bit))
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

;;; The syntax of a character is its entry in the current readtable (see
;;; Readtables, below): a list of its syntax type, :WHITESPACE, :TERMINATING,
;;; :NON-TERMINATING, :SINGLE-ESCAPE or :MULTIPLE-ESCAPE; for a macro
;;; character, its function, of a stream and the character; the function of
;;; Core that reads its syntax, of the code of the character, or NIL; and for a
;;; dispatching macro character, its table of dispatch functions. A character
;;; without an entry is a constituent.
(defvar *readtable*)

(defun %syntax-entry (code)
  (cond ((< code 0) nil)
        ((< code 128) (svref (%structure-ref *readtable* 1) code))
        (t (gethash code (%structure-ref *readtable* 2)))))
(defun %syntax-type (code)
  (let ((entry (%syntax-entry code))) (if entry (car entry) :constituent)))

(defun %whitespace-code-p (code) (eq (%syntax-type code) :whitespace))
(defun %terminating-code-p (code) (eq (%syntax-type code) :terminating))
(defun %delimiter-code-p (code)
  (or (= code -1) (member (%syntax-type code) '(:whitespace :terminating))))

(defun %reader-error (message &optional object)
  "Signals that the syntax read is not well formed. 12-streams.lisp redefines
it to signal a READER-ERROR, once conditions are defined."
  (error (concatenate 'string "Reader error: " message) object))

(defun %reader-end-of-file (message)
  "Signals that the input ended inside an object. 12-streams.lisp redefines it
to signal an END-OF-FILE, once conditions are defined (CLHS 2.2)."
  (%reader-error message))

;;; The marker of the end of input inside an object.
(defvar *end-marker* (list :end))

;;; The marker returned for a closing parenthesis, and for a form that reads as
;;; nothing (a comment or a feature expression that is false).
(defvar *close-marker* (list :close))
(defvar *nothing-marker* (list :nothing))
(defvar *dot-marker* (list :dot)
  "What the reader returns for a token of one dot: a fresh object, so that no
symbol read by name is taken for it.")

(defun %skip-to-line-end ()
  (loop (let ((code (%reader-next-code)))
          (when (or (= code -1) (= code 10)) (return)))))

(defun %skip-block-comment ()
  (let ((depth 1) (previous 0))
    (loop (let ((code (%reader-next-code)))
            (cond ((= code -1) (%reader-end-of-file "end of input in a block comment"))
                  ((and (= previous 124) (= code 35)) (setq depth (- depth 1)) (setq code 0))
                  ((and (= previous 35) (= code 124)) (setq depth (+ depth 1)) (setq code 0)))
            (when (= depth 0) (return))
            (setq previous code)))))

;;; Reads an object, or returns a marker. EOF is returned at the end of the
;;; source.
(defun %read-object (eof)
  (let ((code (%reader-next-code)))
    (if (= code -1)
        eof
        (let ((entry (%syntax-entry code)))
          (case (if entry (car entry) :constituent)
            ((:whitespace) (%read-object eof))
            ((:terminating :non-terminating)
             (cond ((fourth entry) (%read-dispatch (fourth entry)))
                   ((third entry) (funcall (third entry) code))
                   (t (%call-reader-macro (second entry) *reader-source* (code-char code)))))
            (t (%reader-unread-code code) (%read-token-object)))))))

;;; The object that the reader macro FUNCTION reads, or the marker of nothing
;;; when it returns no values.
(defun %call-reader-macro (function &rest arguments)
  (let ((values (multiple-value-list (apply function arguments))))
    (if values (car values) *nothing-marker*)))

;;; Reads an object, skipping comments; signals an error at the end of input.
(defun %read-required ()
  (let ((object (%read-object *end-marker*)))
    (cond ((eq object *nothing-marker*) (%read-required))
          ((eq object *end-marker*) (%reader-end-of-file "end of input before an object"))
          ((eq object *close-marker*) (%reader-error "unexpected close parenthesis"))
          (t object))))

(defun %read-list ()
  (let ((items nil))
    (loop (let ((object (%read-object nil)))
            (cond ((eq object *close-marker*) (return (if *read-suppress* nil (nreverse items))))
                  ((eq object *nothing-marker*))
                  ((eq object *dot-marker*)
                   ;; A dot before any object of the list is an error (CLHS 2.3.3).
                   ;; While *READ-SUPPRESS* is true, the rest of the list is read
                   ;; and the list is NIL.
                   (when *read-suppress*
                     (loop (let ((rest (%read-object *end-marker*)))
                             (cond ((eq rest *close-marker*) (return-from %read-list nil))
                                   ((eq rest *end-marker*)
                                    (%reader-end-of-file "end of input in a list"))))))
                   (when (null items)
                     (%reader-error "a dot before any object of a list"))
                   (let ((tail (%read-required)))
                     (loop (let ((close (%read-object nil)))
                             (cond ((eq close *close-marker*) (return))
                                   ((eq close *nothing-marker*))
                                   ((and (null close) (= (%reader-peek-code) -1))
                                    (%reader-end-of-file "end of input in a list"))
                                   (t (%reader-error "more than one object after a dot")))))
                     (return (if *read-suppress* nil (revappend items tail)))))
                  ((null object)
                   (if (= (%reader-peek-code) -1)
                       (%reader-end-of-file "end of input in a list")
                       (push nil items)))
                  (t (push object items)))))))

;;; Reads a string, which ends at the character of code END, the one that
;;; began it; a single escape character escapes the next (CLHS 2.4.5).
(defun %read-string (end)
  (let ((codes nil))
    (loop (let ((code (%reader-next-code)))
            (cond ((= code -1) (%reader-end-of-file "end of input in a string"))
                  ((= code end) (return (map 'string #'code-char (nreverse codes))))
                  ((eq (%syntax-type code) :single-escape)
                   (let ((next (%reader-next-code)))
                     (when (= next -1) (%reader-end-of-file "end of input in a string"))
                     (push next codes)))
                  (t (push code codes)))))))

(defvar *%backquote-depth* 0
  "The number of backquotes around the form being read, less the commas.")

(defvar *%preserve-whitespace* nil
  "True while READ-PRESERVING-WHITESPACE reads: whitespace that ends a token
is left unread.")

;;; Tokens

;;; Reads a token; returns its characters as a list of (code . escaped) and
;;; whether any character was escaped. The first character may be given.
(defun %read-token ()
  (let ((characters nil) (escaped nil))
    (loop (let* ((code (%reader-next-code))
                 (type (if (= code -1) :end (%syntax-type code))))
            (cond ((member type '(:end :whitespace :terminating))
                   ;; Whitespace that ends a token is consumed with it, unless
                   ;; READ-PRESERVING-WHITESPACE reads (CLHS 23.1.3).
                   (unless (and (eq type :whitespace) (not *%preserve-whitespace*))
                     (%reader-unread-code code))
                   (return (values (nreverse characters) escaped)))
                  ((eq type :single-escape)
                   (setq escaped t)
                   (let ((next (%reader-next-code)))
                     (when (= next -1) (%reader-end-of-file "end of input after a single escape"))
                     (push (cons next t) characters)))
                  ((eq type :multiple-escape)
                   (setq escaped t)
                   (loop (let ((code (%reader-next-code)))
                           (cond ((= code -1) (%reader-end-of-file "end of input in a symbol"))
                                 ((eq (%syntax-type code) :multiple-escape) (return))
                                 ((eq (%syntax-type code) :single-escape)
                                  (push (cons (%reader-next-code) t) characters))
                                 (t (push (cons code t) characters))))))
                  ;; A character of the invalid constituent trait, unescaped in
                  ;; a token, is an error (CLHS 2.1.4.3).
                  ((and (member code '(8 9 10 12 13 32 127)) (not *read-suppress*))
                   (%reader-error "invalid constituent character" (code-char code)))
                  (t (push (cons code nil) characters)))))))

;;; The case in which the unescaped letters of the token CHARACTERS are read:
;;; the readtable case, except that :INVERT preserves the case of a token whose
;;; unescaped letters are not all of one case (CLHS 23.1.2).
(defun %token-case-mode (characters)
  (let ((case (if (boundp '*readtable*) (%structure-ref *readtable* 0) :upcase)))
    (if (eq case :invert)
        (let ((upper nil) (lower nil))
          (dolist (c characters)
            (unless (cdr c)
              (let ((character (code-char (car c))))
                (when (upper-case-p character) (setq upper t))
                (when (lower-case-p character) (setq lower t)))))
          (if (and upper lower) :preserve :invert))
        case)))

(defun %token-string (characters &optional (mode (%token-case-mode characters)))
  (map 'string
       (lambda (c)
         (let ((character (code-char (car c))))
           (if (cdr c)
               character
               (case mode
                 ((:upcase) (char-upcase character))
                 ((:downcase) (char-downcase character))
                 ((:invert) (if (upper-case-p character) (char-downcase character) (char-upcase character)))
                 (t character)))))
       characters))

(defun %read-token-object ()
  (multiple-value-bind (characters escaped) (%read-token)
    (let ((string (%token-string characters)))
      (cond ((and *read-suppress* (not escaped) (string= string ".")) *dot-marker*)
            (*read-suppress* nil)
            ((and (not escaped) (string= string ".")) *dot-marker*)
            ;; A token of dots alone, unescaped, is an error (CLHS 2.3.3).
            ((and (not escaped) (every (lambda (c) (char= c #\.)) string))
             (%reader-error "a token of dots" string))
            ((and (not escaped) (%parse-number string *read-base*)))
            (t (%token-symbol characters))))))

;;; The symbol of a token, with its package prefix.
(defun %token-symbol (characters)
  (let ((mode (%token-case-mode characters))
        (colon (position-if (lambda (c) (and (= (car c) 58) (not (cdr c)))) characters)))
    (cond ((null colon) (values (intern (%token-string characters mode) *package*)))
          ((= colon 0) (values (intern (%token-string (cdr characters) mode) *keyword-package*)))
          (t (let* ((package-name (%token-string (subseq characters 0 colon) mode))
                    (package (or (find-package package-name)
                                 (%reader-error "no package named" package-name)))
                    (internal (and (< (+ colon 1) (length characters))
                                   (= (car (nth (+ colon 1) characters)) 58)))
                    (name (%token-string (nthcdr (if internal (+ colon 2) (+ colon 1)) characters) mode)))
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
            (when (zerop (%digits-value denominator radix))
              (%reader-error "a ratio with a denominator of zero" string))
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
;;; N, rounded to nearest, ties to even: 53 significant bits for a normal
;;; double, fewer for a subnormal, whose least bit is two to the power -1074.
(defun %integer-to-double (n scale)
  (let* ((length (integer-length n))
         (top (+ length scale))
         (precision (if (>= top -1021) 53 (+ top 1074)))
         (excess (- length precision)))
    (when (> excess 0)
      (let* ((kept (ash n (- excess)))
             (dropped (- n (ash kept excess)))
             (half (ash 1 (- excess 1))))
        (setq n (if (or (> dropped half) (and (= dropped half) (oddp kept))) (+ kept 1) kept))
        (setq scale (+ scale excess))
        (when (= (integer-length n) 54) (setq n (ash n -1)) (setq scale (+ scale 1)))))
    (let* ((length (integer-length n))
           (exponent (+ length -1 scale)))
      (cond ((= n 0) (%double-from-bits 0 0))
            ((> exponent 1023) (%double-from-bits 2146435072 0))
            ((>= exponent -1022)
             ;; Place the leading bit of N as the hidden bit.
             (let ((mantissa (ash n (- 53 length))) (biased (+ exponent 1023)))
               (%double-from-bits (logior (ash biased 20) (logand (ash mantissa -32) 1048575))
                                  (logand mantissa 4294967295))))
            (t
             ;; A subnormal: the fraction is N in units of two to the power -1074.
             (let ((fraction (ash n (+ scale 1074))))
               (%double-from-bits (ash fraction -32) (logand fraction 4294967295))))))))

;;; Dispatching macros

;;; The names of characters: the standard and semi-standard names (CLHS
;;; 13.1.7), then the abbreviations among the formal name aliases of Unicode for
;;; the control characters, which are the non-graphic characters of Core (plan
;;; decision 2.16; Unicode, NameAliases.txt). CHAR-NAME gives the first name of
;;; a code here; the reader accepts all of them.
(defvar *character-names*
  '(("SPACE" . 32) ("NEWLINE" . 10) ("TAB" . 9) ("RETURN" . 13) ("LINEFEED" . 10)
    ("PAGE" . 12) ("BACKSPACE" . 8) ("RUBOUT" . 127) ("NUL" . 0) ("NULL" . 0) ("ESCAPE" . 27)
    ("SOH" . 1) ("STX" . 2) ("ETX" . 3) ("EOT" . 4) ("ENQ" . 5) ("ACK" . 6) ("BEL" . 7) ("BS" . 8)
    ("HT" . 9) ("LF" . 10) ("NL" . 10) ("EOL" . 10) ("VT" . 11) ("FF" . 12) ("CR" . 13) ("SO" . 14)
    ("SI" . 15) ("DLE" . 16) ("DC1" . 17) ("DC2" . 18) ("DC3" . 19) ("DC4" . 20) ("NAK" . 21)
    ("SYN" . 22) ("ETB" . 23) ("CAN" . 24) ("EOM" . 25) ("EM" . 25) ("SUB" . 26) ("ESC" . 27)
    ("FS" . 28) ("GS" . 29) ("RS" . 30) ("US" . 31) ("DEL" . 127)
    ("PAD" . 128) ("HOP" . 129) ("BPH" . 130) ("NBH" . 131) ("IND" . 132) ("NEL" . 133) ("SSA" . 134)
    ("ESA" . 135) ("HTS" . 136) ("HTJ" . 137) ("VTS" . 138) ("PLD" . 139) ("PLU" . 140) ("RI" . 141)
    ("SS2" . 142) ("SS3" . 143) ("DCS" . 144) ("PU1" . 145) ("PU2" . 146) ("STS" . 147) ("CCH" . 148)
    ("MW" . 149) ("SPA" . 150) ("EPA" . 151) ("SOS" . 152) ("SGC" . 153) ("SCI" . 154) ("CSI" . 155)
    ("ST" . 156) ("OSC" . 157) ("PM" . 158) ("APC" . 159)))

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

;;; Reads a dispatching macro: an optional decimal argument, a sub-character,
;;; and the syntax of the function TABLE gives that sub-character, in upper
;;; case. An entry of TABLE is a list of its function, of a stream, the
;;; sub-character and the argument; the function of Core that reads its
;;; syntax, of the argument, or NIL; and whether that function reads its
;;; syntax itself while *READ-SUPPRESS* is true.
(defun %read-dispatch (table)
  (let ((code (%reader-next-code)) (argument nil))
    (loop (let ((weight (and (>= code 48) (<= code 57) (- code 48))))
            (unless weight (return))
            (setq argument (+ (* 10 (or argument 0)) weight))
            (setq code (%reader-next-code))))
    (when (= code -1) (%reader-end-of-file "end of input in a dispatching macro"))
    ;; #<, # and whitespace, and #) are errors, even while *READ-SUPPRESS* is
    ;; true (CLHS 2.4.8.20 to 2.4.8.22).
    (when (or (= code 60) (= code 41) (%whitespace-code-p code))
      (%reader-error "an object that cannot be read" (code-char code)))
    (let* ((character (code-char code))
           (entry (gethash (char-upcase character) table)))
      (cond ((null entry)
             (if *read-suppress*
                 (%read-suppressed-dispatch (char-upcase character))
                 (%reader-error "unsupported dispatching macro character" character)))
            ((second entry)
             (if (and *read-suppress* (not (third entry)))
                 (%read-suppressed-dispatch (char-upcase character))
                 (funcall (second entry) argument)))
            (t (%call-reader-macro (first entry) *reader-source* character argument))))))

(defun %read-bit-vector (argument)
  "#*: a bit vector; with an argument N, of N bits, the last repeated (CLHS
2.4.8.4)."
  (let* ((text (if (%delimiter-code-p (%reader-peek-code)) "" (%token-string (%read-token))))
         (count (length text)))
    (unless (every (lambda (c) (member c '(#\0 #\1))) text)
      (%reader-error "#* requires bits" text))
    (when (and argument (or (> count argument) (and (> argument 0) (= count 0))))
      (%reader-error "#* has the wrong number of bits for its argument" argument))
    (let ((bits (make-array (or argument count) :element-type 'bit)))
      (dotimes (i (length bits) bits)
        (setf (aref bits i) (if (char= (char text (min i (- count 1))) #\1) 1 0))))))

(defun %read-array (argument)
  "#nA: an array of rank N from nested sequences (CLHS 2.4.8.12)."
  (unless argument (%reader-error "#A requires a rank" argument))
  (let* ((contents (%read-required))
         (dimensions (let ((dimensions nil) (level contents))
                       (dotimes (i argument (nreverse dimensions))
                         (unless (or (listp level) (vectorp level))
                           (%reader-error "#A contents do not have the rank" argument))
                         (push (length level) dimensions)
                         (setq level (if (plusp (length level)) (elt level 0) nil))))))
    (make-array dimensions :initial-contents contents)))

(defun %read-complex (argument)
  "#C: a list of two reals, the real and imaginary parts (CLHS 2.4.8.11)."
  (let ((parts (%read-required)))
    (unless (and (consp parts) (consp (cdr parts)) (null (cddr parts))
                 (realp (car parts)) (realp (cadr parts)))
      (%reader-error "#C requires a list of two reals" parts))
    (complex (car parts) (cadr parts))))

(defun %read-in-radix (radix)
  "A rational in RADIX, from 2 to 36 (CLHS 2.4.8.7 to 2.4.8.10)."
  (unless (and (integerp radix) (<= 2 radix 36)) (%reader-error "the radix is not from 2 to 36" radix))
  (multiple-value-bind (characters escaped) (%read-token)
    (let ((number (and (not escaped) (%parse-number (%token-string characters) radix))))
      (unless (rationalp number) (%reader-error "not a rational in the radix" radix))
      number)))

(defun %read-feature-conditional (plus)
  "#+ when PLUS, #-: the next object when the feature expression is true for
#+, false for #-, and otherwise nothing. The feature expression is read as
keywords, and a form that is skipped is read with *READ-SUPPRESS* true (CLHS
2.4.8.17). Within a skipped form both are read suppressed."
  (if *read-suppress*
      (progn (%read-required) (%read-required) *nothing-marker*)
      (let ((feature (%read-feature-expression)))
        (if (eq (not (%feature-true-p feature)) plus)
            (let ((*read-suppress* t)) (%read-required) *nothing-marker*)
            (%read-required)))))

;;; Labels: #n= and #n# (CLHS 2.4.8.15, 2.4.8.16). *READ-LABELS* holds the
;;; labels of the outermost call of the reader, an alist from the numbers of
;;; labels to the objects they label, or to their placeholders while the
;;; objects are read.
(defvar *read-labels* nil)

(defun %read-label-definition (argument)
  (unless argument (%reader-error "#= requires a label" argument))
  (when (assoc argument *read-labels*) (%reader-error "the label is already defined" argument))
  (let* ((placeholder (list '%label-placeholder argument))
         (entry (cons argument placeholder)))
    (push entry *read-labels*)
    (let ((object (%read-required)))
      (setf (cdr entry) object)
      (%replace-placeholder object placeholder object nil))))

(defun %read-label-reference (argument)
  (let ((entry (assoc argument *read-labels*)))
    (unless entry (%reader-error "the label is not defined" argument))
    (cdr entry)))

;;; Replaces PLACEHOLDER by OBJECT within TREE: in the cars and cdrs of conses
;;; and the elements of arrays, each visited once; returns TREE, or OBJECT when
;;; TREE is the placeholder.
(defun %replace-placeholder (tree placeholder object visited)
  (let ((visited (list visited)))
    (labels ((walk (x)
               (cond ((eq x placeholder) object)
                     ((member x (car visited) :test #'eq) x)
                     ((consp x)
                      (push x (car visited))
                      (setf (car x) (walk (car x)))
                      (setf (cdr x) (walk (cdr x)))
                      x)
                     ((and (arrayp x) (not (stringp x)) (not (bit-vector-p x)))
                      (push x (car visited))
                      (dotimes (i (array-total-size x) x)
                        (setf (row-major-aref x i) (walk (row-major-aref x i)))))
                     (t x))))
      (walk tree))))

(defun %read-structure (argument)
  "#S: a structure, made by the keyword constructor of the structure type its
list names, with the slot names as keywords (CLHS 2.4.8.13)."
  (let ((form (%read-required)))
    (unless (and (consp form) (symbolp (car form)) (listp (cdr form)) (evenp (length (cdr form))))
      (%reader-error "#S requires a structure type and slot values" form))
    (let ((constructor (get (car form) '%keyword-constructor)))
      (unless constructor (%reader-error "#S names no structure with a keyword constructor" (car form)))
      (let ((arguments nil))
        (do ((tail (cdr form) (cddr tail))) ((null tail))
          (push (intern (string (car tail)) *keyword-package*) arguments)
          (push (cadr tail) arguments))
        (apply constructor (nreverse arguments))))))

(defun %standard-dispatch-table ()
  "The table of the standard dispatching macro character #."
  (let ((table (make-hash-table)))
    (flet ((add (character function &optional suppress-safe)
             (setf (gethash character table)
                   (list (%standard-dispatch-function function) function suppress-safe))))
      (add #\' (lambda (argument) (list 'function (%read-required))))
      (add #\\ (lambda (argument) (%read-character-literal)))
      (add #\( (lambda (argument)
                 (let ((elements (%read-list)))
                   (unless (listp (cdr (last elements)))
                     (%reader-error "a dot in a vector"))
                   (if argument
                       (let ((vector (make-array argument :initial-element (car (last elements)))))
                         (when (> (length elements) argument)
                           (%reader-error "more elements than the length of the vector" argument))
                         (when (and (> argument 0) (null elements))
                           (%reader-error "a vector with a length and no elements" argument))
                         (let ((i 0)) (dolist (e elements vector) (setf (svref vector i) e) (setq i (+ i 1)))))
                       (coerce elements 'simple-vector)))))
      (add #\* #'%read-bit-vector)
      (add #\A #'%read-array)
      (add #\C #'%read-complex)
      (add #\| (lambda (argument) (%skip-block-comment) *nothing-marker*) t)
      (add #\: (lambda (argument)
                 (multiple-value-bind (characters escaped) (%read-token)
                   ;; A package marker in the token is an error (CLHS 2.4.8.5).
                   (when (find-if (lambda (c) (and (= (car c) 58) (not (cdr c)))) characters)
                     (%reader-error "a package marker in an uninterned symbol"))
                   (make-symbol (%token-string characters)))))
      (add #\. (lambda (argument)
                 (if *read-eval*
                     (eval-compiled (%read-required))
                     (%reader-error "*READ-EVAL* is false"))))
      (add #\B (lambda (argument) (%read-in-radix 2)))
      (add #\O (lambda (argument) (%read-in-radix 8)))
      (add #\X (lambda (argument) (%read-in-radix 16)))
      (add #\R (lambda (argument) (%read-in-radix argument)))
      (add #\+ (lambda (argument) (%read-feature-conditional t)) t)
      (add #\- (lambda (argument) (%read-feature-conditional nil)) t)
      (add #\S #'%read-structure)
      (add #\= #'%read-label-definition)
      (add #\# #'%read-label-reference))
    table))

;;; Readtables (CLHS 23.1.2). A readtable is a structure of type READTABLE: 0,
;;; its case; 1, a simple vector of the syntax entries of the characters of
;;; codes below 128; 2, a hash table of those of the other characters.

(defun readtablep (object) (eq (%structure-type object) 'readtable))

(defun %make-readtable ()
  (let ((readtable (%make-structure 'readtable 3)))
    (%structure-set readtable 0 :upcase)
    (%structure-set readtable 1 (make-array 128 :initial-element nil))
    (%structure-set readtable 2 (make-hash-table))
    readtable))

(defun %readtable-entry (readtable code)
  (if (< code 128)
      (svref (%structure-ref readtable 1) code)
      (gethash code (%structure-ref readtable 2))))
(defun %set-readtable-entry (readtable code entry)
  (if (< code 128)
      (setf (svref (%structure-ref readtable 1) code) entry)
      (if entry
          (setf (gethash code (%structure-ref readtable 2)) entry)
          (remhash code (%structure-ref readtable 2))))
  entry)

(defun %copy-entry (entry)
  "A copy of the syntax entry ENTRY, with a copy of its dispatch table."
  (and entry
       (list (first entry) (second entry) (third entry)
             (and (fourth entry)
                  (let ((table (make-hash-table)))
                    (maphash (lambda (key value) (setf (gethash key table) value)) (fourth entry))
                    table)))))

;;; The function of a standard macro character, for GET-MACRO-CHARACTER: it
;;; reads with the function of Core FUNCTION from STREAM, and returns no values
;;; for a comment.
(defun %standard-macro-function (function)
  (lambda (stream character)
    (let ((object (%with-reader-stream stream (lambda () (funcall function (char-code character))))))
      (cond ((eq object *nothing-marker*) (values))
            ((eq object *close-marker*) (%reader-error "an unmatched close parenthesis" character))
            (t object)))))
(defun %standard-dispatch-function (function)
  (lambda (stream character argument)
    (let ((object (%with-reader-stream stream (lambda () (funcall function argument)))))
      (if (eq object *nothing-marker*) (values) object))))

;;; Calls THUNK with the reader reading from STREAM, when that is not already
;;; its source.
(defun %with-reader-stream (stream thunk)
  (if (or (eq stream *reader-source*) (null stream) (eq stream t))
      (funcall thunk)
      (let ((*reader-source* (%input-stream stream))) (funcall thunk))))

(defun %make-standard-readtable ()
  (let ((readtable (%make-readtable)))
    (dolist (code '(9 10 12 13 32 65279))
      (%set-readtable-entry readtable code (list :whitespace nil nil nil)))
    (%set-readtable-entry readtable 92 (list :single-escape nil nil nil))
    (%set-readtable-entry readtable 124 (list :multiple-escape nil nil nil))
    (flet ((macro (code function)
             (%set-readtable-entry readtable code
                                   (list :terminating (%standard-macro-function function) function nil))))
      (macro 40 (lambda (code) (%read-list)))
      (macro 41 (lambda (code) *close-marker*))
      (macro 39 (lambda (code) (list 'quote (%read-required))))
      (macro 96 (lambda (code)
                  (let ((*%backquote-depth* (+ *%backquote-depth* 1)))
                    (list 'quasiquote (%read-required)))))
      (macro 44 (lambda (code)
                  ;; A comma outside a backquote is an error (CLHS 2.4.7).
                  (when (and (<= *%backquote-depth* 0) (not *read-suppress*))
                    (%reader-error "a comma outside a backquote"))
                  (let ((*%backquote-depth* (- *%backquote-depth* 1)))
                    (if (= (%reader-peek-code) 64)
                        (progn (%reader-next-code) (list 'unquote-splicing (%read-required)))
                        (list 'unquote (%read-required))))))
      (macro 34 #'%read-string)
      (macro 59 (lambda (code) (%skip-to-line-end) *nothing-marker*)))
    (let ((table (%standard-dispatch-table)))
      (%set-readtable-entry readtable 35
                            (list :non-terminating (%dispatcher table) nil table)))
    readtable))

(defun %dispatcher (table)
  "The function of a dispatching macro character whose table is TABLE."
  (lambda (stream character)
    (let ((object (%with-reader-stream stream (lambda () (%read-dispatch table)))))
      (if (eq object *nothing-marker*) (values) object))))

(defvar *standard-readtable* (%make-standard-readtable)
  "The standard readtable, which is never modified (CLHS 2.1.1.2).")

(defun %readtable-designator (readtable)
  (cond ((null readtable) *standard-readtable*)
        ((readtablep readtable) readtable)
        (t (error 'type-error :datum readtable :expected-type '(or null readtable)))))

(defun copy-readtable (&optional (from-readtable *readtable*) to-readtable)
  "A copy of FROM-READTABLE, by default the current one, NIL for the standard
readtable; copied into TO-READTABLE when it is given."
  (let ((from (%readtable-designator from-readtable))
        (to (or to-readtable (%make-readtable))))
    (unless (readtablep to) (error 'type-error :datum to :expected-type 'readtable))
    (%structure-set to 0 (%structure-ref from 0))
    (dotimes (code 128)
      (setf (svref (%structure-ref to 1) code) (%copy-entry (svref (%structure-ref from 1) code))))
    (clrhash (%structure-ref to 2))
    (maphash (lambda (code entry) (setf (gethash code (%structure-ref to 2)) (%copy-entry entry)))
             (%structure-ref from 2))
    to))

(setq *readtable* (copy-readtable nil))

(defun readtable-case (readtable)
  "The case of READTABLE: :UPCASE, :DOWNCASE, :PRESERVE or :INVERT."
  (unless (readtablep readtable) (error 'type-error :datum readtable :expected-type 'readtable))
  (%structure-ref readtable 0))
(defun %set-readtable-case (readtable case)
  (unless (readtablep readtable) (error 'type-error :datum readtable :expected-type 'readtable))
  (unless (member case '(:upcase :downcase :preserve :invert))
    (error 'type-error :datum case :expected-type '(member :upcase :downcase :preserve :invert)))
  (%structure-set readtable 0 case)
  case)
(%set-setf-expander 'readtable-case
                    (lambda (arguments value) (list '%set-readtable-case (car arguments) value)))

(defun %check-readtable (readtable)
  (unless (readtablep readtable) (error 'type-error :datum readtable :expected-type 'readtable))
  readtable)

(defun set-syntax-from-char (to-char from-char &optional (to-readtable *readtable*) from-readtable)
  "Gives TO-CHAR in TO-READTABLE the syntax of FROM-CHAR in FROM-READTABLE, by
default the standard readtable; a dispatching macro character's table is
copied with it."
  (%set-readtable-entry (%check-readtable to-readtable) (char-code to-char)
                        (%copy-entry (%readtable-entry (%readtable-designator from-readtable)
                                                       (char-code from-char))))
  t)

(defun set-macro-character (char new-function &optional non-terminating-p (readtable *readtable*))
  "Makes CHAR a macro character of READTABLE, read by NEW-FUNCTION."
  (%set-readtable-entry (%check-readtable readtable) (char-code char)
                        (list (if non-terminating-p :non-terminating :terminating)
                              (if (symbolp new-function) (symbol-function new-function) new-function)
                              nil nil))
  t)

(defun get-macro-character (char &optional (readtable *readtable*))
  "The function of the macro character CHAR in READTABLE, and whether it is
non-terminating; NIL and NIL when CHAR is not a macro character."
  (let ((entry (%readtable-entry (%readtable-designator readtable) (char-code char))))
    (if (and entry (member (first entry) '(:terminating :non-terminating)))
        (values (second entry) (eq (first entry) :non-terminating))
        (values nil nil))))

(defun make-dispatch-macro-character (char &optional non-terminating-p (readtable *readtable*))
  "Makes CHAR a dispatching macro character of READTABLE, with an empty table."
  (let ((table (make-hash-table)))
    (%set-readtable-entry (%check-readtable readtable) (char-code char)
                          (list (if non-terminating-p :non-terminating :terminating)
                                (%dispatcher table) nil table)))
  t)

(defun %dispatch-table (disp-char readtable)
  (let ((entry (%readtable-entry readtable (char-code disp-char))))
    (or (and entry (fourth entry))
        (error "Not a dispatching macro character:" disp-char))))

(defun set-dispatch-macro-character (disp-char sub-char new-function &optional (readtable *readtable*))
  "Makes NEW-FUNCTION the function of SUB-CHAR after DISP-CHAR in READTABLE."
  (when (digit-char-p sub-char) (error "A digit cannot be the sub-character of a dispatching macro:" sub-char))
  (setf (gethash (char-upcase sub-char) (%dispatch-table disp-char (%check-readtable readtable)))
        (list (if (symbolp new-function) (symbol-function new-function) new-function) nil nil))
  t)

(defun get-dispatch-macro-character (disp-char sub-char &optional (readtable *readtable*))
  "The function of SUB-CHAR after DISP-CHAR in READTABLE, or NIL."
  (let ((entry (gethash (char-upcase sub-char)
                        (%dispatch-table disp-char (%readtable-designator readtable)))))
    (and entry (not (digit-char-p sub-char)) (first entry))))

(defun %add-standard-dispatch (character function)
  "Adds the dispatching macro #CHARACTER, read by the function of Core
FUNCTION of the argument, to the standard readtable and the current one."
  (dolist (readtable (list *standard-readtable* *readtable*))
    (setf (gethash character (%dispatch-table #\# readtable))
          (list (%standard-dispatch-function function) function nil))))

;;; The reader of Core

(defun %read-from-source (eof-error-p eof-value &optional recursive-p)
  (if recursive-p
      (%read-from-source-1 eof-error-p eof-value)
      (let ((*read-labels* nil)) (%read-from-source-1 eof-error-p eof-value))))

(defun %read-from-source-1 (eof-error-p eof-value)
  (let ((eof (list :eof)))
    (loop (let ((object (%read-object eof)))
            (cond ((eq object eof)
                   (if eof-error-p (%reader-end-of-file "end of input") (return eof-value)))
                  ((eq object *nothing-marker*))
                  ((eq object *close-marker*) (%reader-error "unexpected close parenthesis"))
                  ((eq object *dot-marker*)
                   (if *read-suppress* (return nil) (%reader-error "dot outside a list")))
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
  "The integer in RADIX that STRING holds from START to END, between optional
whitespace, and the index where parsing stopped; a PARSE-ERROR for anything
else, unless JUNK-ALLOWED, which stops at the first character that is not part
of the integer and gives NIL for none (CLHS, PARSE-INTEGER)."
  (let* ((end (or end (length string)))
         (index start)
         (sign 1)
         (value 0)
         (digits 0))
    (flet ((whitespacep (character)
             (member (char-code character) '(32 9 10 12 13)))
           (failure ()
             (error '%simple-parse-error :format-control "Not an integer: ~S"
                                         :format-arguments (list (subseq string start end)))))
      (loop (when (or (>= index end) (not (whitespacep (char string index)))) (return))
            (setq index (+ index 1)))
      (when (and (< index end) (member (char string index) '(#\+ #\-)))
        (when (char= (char string index) #\-) (setq sign -1))
        (setq index (+ index 1)))
      (loop (when (>= index end) (return))
            (let ((weight (digit-char-p (char string index) radix)))
              (unless weight (return))
              (setq value (+ (* value radix) weight) digits (+ digits 1) index (+ index 1))))
      (cond (junk-allowed (values (if (> digits 0) (* sign value) nil) index))
            (t (loop (when (or (>= index end) (not (whitespacep (char string index)))) (return))
                     (setq index (+ index 1)))
               (when (or (= digits 0) (< index end)) (failure))
               (values (* sign value) index))))))

;;; The reader of Core takes over: the symbols of the seed are given packages,
;;; keywords are made from them, and every form read from now on is read by
;;; %CORE-READ.
(progn
  (%initialize-packages)
  (fset 'intern #'%intern-in-package)
  (fset '%keywordp #'keywordp)
  (fset '%make-keyword (lambda (name) (values (intern name *keyword-package*))))
  (fset 'read #'%core-read))
