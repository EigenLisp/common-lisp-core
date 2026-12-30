;;;; 26-format.lisp
;;;; FORMAT and FORMATTER (CLHS 22.3), with all the standard directives.
;;;;
;;;; Copyright (c) 2026 The EigenLisp Contributors. MIT License.
;;;;
;;;; 07-printer.lisp defines a FORMAT of a few directives for the boot; this
;;;; file redefines it. A control string is parsed into a list of tokens:
;;;; strings of literal text, and directives, of which those that enclose
;;;; others (~[, ~{, ~(, ~<) hold their clauses. The tokens are then
;;;; interpreted with the arguments.

;;; Parsing

(defstruct (%directive (:copier nil))
  "A directive of a control string."
  character parameters colon at start
  clauses separators close name)

(defun %format-error (control index message &rest arguments)
  (error "FORMAT error in ~S at ~D: ~?" control index message arguments))

(defun %parse-parameters (control index)
  "The parameters, the colon and at-sign modifiers and the directive
character after the tilde before INDEX; and the index after them."
  (let ((parameters nil) (colon nil) (at nil) (length (length control)))
    (flet ((next () (if (< index length) (char control index) (%format-error control index "unterminated directive"))))
      ;; Parameters, separated by commas.
      (loop
        (let ((c (next)) (parameter nil) (given t))
          (cond ((or (digit-char-p c) (member c '(#\+ #\-)))
                 (let ((end (or (position-if-not #'digit-char-p control :start (+ index 1)) length)))
                   (setq parameter (parse-integer control :start index :end end))
                   (setq index end)))
                ((char= c #\') (setq parameter (char control (+ index 1))) (setq index (+ index 2)))
                ((char-equal c #\v) (setq parameter :v) (setq index (+ index 1)))
                ((char= c #\#) (setq parameter :count) (setq index (+ index 1)))
                ((char= c #\,) (setq given nil))
                (t (return)))
          (push parameter parameters)
          (if (char= (next) #\,)
              (setq index (+ index 1))
              (progn (unless given (pop parameters)) (return)))))
      ;; Modifiers.
      (loop (let ((c (next)))
              (cond ((char= c #\:)
                     (when colon (%format-error control index "two colon modifiers"))
                     (setq colon t))
                    ((char= c #\@)
                     (when at (%format-error control index "two at-sign modifiers"))
                     (setq at t))
                    (t (return))))
            (setq index (+ index 1)))
      (values (nreverse parameters) colon at (next) (+ index 1)))))

(defun %parse-control (control index closers)
  "The tokens of CONTROL from INDEX up to a directive whose character is in
CLOSERS, or to its end when CLOSERS is NIL; and the closing directive and the
index after it."
  (let ((tokens nil) (length (length control)))
    (loop
      (let ((tilde (position #\~ control :start index)))
        (when (or (null tilde) (> tilde index))
          (push (subseq control index (or tilde length)) tokens))
        (when (null tilde)
          (when closers (%format-error control length "~A expected" (coerce closers 'string)))
          (return (values (nreverse tokens) nil length)))
        (multiple-value-bind (parameters colon at character next) (%parse-parameters control (+ tilde 1))
          (let ((directive (make-%directive :character (char-upcase character) :parameters parameters
                                            :colon colon :at at :start tilde)))
            (setq index next)
            (case (%directive-character directive)
              ((#\Newline)
               ;; ~Newline ignores the newline and the blanks after it; with :,
               ;; only the newline; with @, the blanks, keeping the newline.
               (let ((end (or (position-if-not (lambda (c) (member c '(#\Space #\Tab))) control :start index)
                              length)))
                 (when at (push (string #\Newline) tokens))
                 (if colon
                     nil
                     (setq index end))))
              ((#\/)
               (let ((end (or (position #\/ control :start index)
                              (%format-error control index "unterminated ~~/"))))
                 (setf (%directive-name directive) (subseq control index end))
                 (setq index (+ end 1))
                 (push directive tokens)))
              ((#\[ #\{ #\( #\<)
               (setq index (%parse-enclosing control directive index))
               (push directive tokens))
              (t
               (when (and closers (member (%directive-character directive) closers))
                 (return (values (nreverse tokens) directive index)))
               (when (member (%directive-character directive) '(#\] #\} #\) #\> #\;))
                 (%format-error control tilde "unexpected ~~~A" (%directive-character directive)))
               (push directive tokens)))))))))

(defun %parse-enclosing (control directive index)
  "Parses the clauses of DIRECTIVE, which encloses others, from INDEX; returns
the index after its closing directive."
  (let ((close (cdr (assoc (%directive-character directive) '((#\[ . #\]) (#\{ . #\}) (#\( . #\)) (#\< . #\>)))))
        (clauses nil) (separators nil) (start index))
    (loop
      (multiple-value-bind (tokens closer next)
          (%parse-control control index (if (member close '(#\] #\>)) (list close #\;) (list close)))
        (push tokens clauses)
        (setq index next)
        (when (char= (%directive-character closer) close)
          ;; ~{~} takes its control string from an argument only when nothing
          ;; at all stands between ~{ and ~}, not when the text there is
          ;; ignored, as that of ~Newline is (CLHS 22.3.7.4).
          (when (and (char= close #\}) (= (%directive-start closer) start))
            (setf (%directive-name directive) :empty))
          (setf (%directive-clauses directive) (nreverse clauses))
          (setf (%directive-separators directive) (nreverse separators))
          (setf (%directive-close directive) closer)
          (return index))
        (push closer separators)))))

;;; Justification and pretty printing. An error is signaled when a directive
;;; of pretty printing, ~W, ~_, ~I, ~:T or a logical block ~<...~:>, is within
;;; a justification ~<...~>, or is in the same control string as a
;;; justification with ~:; (CLHS 22.3.5.2).

(defun %logical-block-directive-p (token)
  "Whether TOKEN is the directive of a logical block, ~<...~:>."
  (and (%directive-p token) (char= (%directive-character token) #\<)
       (%directive-colon (%directive-close token))))

(defun %justification-directive-p (token)
  "Whether TOKEN is the directive of a justification, ~<...~>."
  (and (%directive-p token) (char= (%directive-character token) #\<)
       (not (%directive-colon (%directive-close token)))))

(defun %pretty-directive-p (token)
  "Whether TOKEN is ~W, ~_, ~I, ~:T or a logical block."
  (and (%directive-p token)
       (or (member (%directive-character token) '(#\W #\_ #\I))
           (and (char= (%directive-character token) #\T) (%directive-colon token))
           (%logical-block-directive-p token))))

(defun %directive-tokens (tokens)
  "TOKENS and all the tokens within their directives."
  (mapcan (lambda (token)
            (cons token (and (%directive-p token)
                             (mapcan (lambda (clause) (%directive-tokens clause))
                                     (%directive-clauses token)))))
          (copy-list tokens)))

(defun %check-justification (control tokens)
  "Signals an error for pretty printing combined with justification in the
TOKENS of CONTROL."
  (let ((all (%directive-tokens tokens)))
    (dolist (token all)
      (when (%justification-directive-p token)
        (let ((within (find-if #'%pretty-directive-p
                               (mapcan (lambda (clause) (%directive-tokens clause))
                                       (%directive-clauses token)))))
          (when within
            (%format-error control (%directive-start within)
                           "~~~A within a justification" (%directive-character within))))
        (when (some #'%directive-colon (%directive-separators token))
          (let ((pretty (find-if #'%pretty-directive-p all)))
            (when pretty
              (%format-error control (%directive-start pretty)
                             "~~~A with a justification that has ~~:;" (%directive-character pretty)))))))))

(defvar *%control-cache* nil "The last control string parsed and its tokens.")

(defun %control-tokens (control)
  (if (and *%control-cache* (eq (car *%control-cache*) control))
      (cdr *%control-cache*)
      (let ((tokens (%parse-control control 0 nil)))
        (%check-justification control tokens)
        (setq *%control-cache* (cons control tokens))
        tokens)))

;;; Arguments

(defvar *%format-arguments* nil "The arguments not yet used.")
(defvar *%format-all* nil "All the arguments of the current control string or iteration.")
(defvar *%format-pop* nil "In a logical block of ~<...~:>, the function that takes an argument.")
(defvar *%format-up* nil "The catch tag that ~^ throws to.")
(defvar *%format-up-outer* nil "The catch tag that ~:^ throws to, in ~:{.")
(defvar *%format-sublists-left* nil
  "The sublists of the enclosing ~:{ that follow the current one: ~:^ without
parameters ends the iteration when there are none (CLHS 22.3.9.2).")
(defvar *%format-control* "" "The control string being interpreted, for errors.")

(defun %next-argument ()
  (cond (*%format-pop* (funcall *%format-pop*))
        ((null *%format-arguments*) (error "FORMAT: no more arguments for ~S" *%format-control*))
        (t (pop *%format-arguments*))))

(defun %resolve-parameters (directive)
  "The parameters of DIRECTIVE, with V and # replaced by their values."
  (mapcar (lambda (parameter)
            (case parameter
              ((:v) (%next-argument))
              ((:count) (length *%format-arguments*))
              (t parameter)))
          (%directive-parameters directive)))

;;; Padding

(defun %write-padded (stream text mincol colinc minpad padchar left)
  "Writes TEXT padded with PADCHAR to at least MINCOL columns: MINPAD
characters, then COLINC at a time; on the left when LEFT is true."
  (let* ((mincol (or mincol 0)) (colinc (or colinc 1)) (minpad (max 0 (or minpad 0)))
         (padchar (or padchar #\Space))
         ;; A negative MINPAD adds no padding, as ansi-test expects.
         (width (+ (length text) minpad)))
    (when (< width mincol)
      (setq width (+ width (* colinc (ceiling (- mincol width) (max colinc 1))))))
    (let ((padding (make-string (- width (length text)) :initial-element padchar)))
      (if left
          (progn (write-string padding stream) (write-string text stream))
          (progn (write-string text stream) (write-string padding stream))))))

;;; Integers

(defun %group-digits (digits commachar interval)
  "DIGITS with COMMACHAR between groups of INTERVAL, from the right."
  (let ((groups nil) (end (length digits)))
    (loop (when (<= end 0) (return))
          (push (subseq digits (max 0 (- end interval)) end) groups)
          (setq end (- end interval)))
    (let ((text (car groups)))
      (dolist (group (cdr groups) text)
        (setq text (concatenate 'string text (string commachar) group))))))

(defun %format-integer (stream argument base parameters colon at)
  "~D and its kin: ARGUMENT in BASE, with the parameters mincol, padchar,
commachar and comma-interval."
  (let ((mincol (first parameters)) (padchar (or (second parameters) #\Space))
        (commachar (or (third parameters) #\,)) (interval (or (fourth parameters) 3)))
    (if (integerp argument)
        (let* ((digits (let ((*print-base* base) (*print-radix* nil)) (princ-to-string (abs argument))))
               (digits (if colon (%group-digits digits commachar interval) digits))
               (text (concatenate 'string (cond ((minusp argument) "-") (at "+") (t "")) digits)))
          (%write-padded stream text mincol 1 0 padchar t))
        ;; Not an integer: printed as by ~A, in the radix of the directive, as
        ;; ~D prints it in decimal (CLHS 22.3.2.2-22.3.2.5).
        (%write-padded stream (let ((*print-base* base) (*print-radix* nil) (*print-escape* nil))
                                (princ-to-string argument))
                       mincol 1 0 padchar t))))

;;; ~R in words and Roman numerals

(defvar *%cardinal-ones*
  #("" "one" "two" "three" "four" "five" "six" "seven" "eight" "nine" "ten" "eleven" "twelve"
    "thirteen" "fourteen" "fifteen" "sixteen" "seventeen" "eighteen" "nineteen"))
(defvar *%cardinal-tens* #("" "" "twenty" "thirty" "forty" "fifty" "sixty" "seventy" "eighty" "ninety"))
(defvar *%ordinal-ones*
  #("" "first" "second" "third" "fourth" "fifth" "sixth" "seventh" "eighth" "ninth" "tenth" "eleventh"
    "twelfth" "thirteenth" "fourteenth" "fifteenth" "sixteenth" "seventeenth" "eighteenth" "nineteenth"))
(defvar *%ordinal-tens*
  #("" "" "twentieth" "thirtieth" "fortieth" "fiftieth" "sixtieth" "seventieth" "eightieth" "ninetieth"))
(defvar *%scale-names*
  #("" " thousand" " million" " billion" " trillion" " quadrillion" " quintillion" " sextillion"
    " septillion" " octillion" " nonillion" " decillion" " undecillion" " duodecillion" " tredecillion"
    " quattuordecillion" " quindecillion" " sexdecillion" " septendecillion" " octodecillion"
    " novemdecillion" " vigintillion"))

(defun %words-below-thousand (n)
  "N, below a thousand, in words."
  (let ((hundreds (floor n 100)) (rest (mod n 100)) (parts nil))
    (when (> hundreds 0) (push (concatenate 'string (svref *%cardinal-ones* hundreds) " hundred") parts))
    (cond ((= rest 0))
          ((< rest 20) (push (svref *%cardinal-ones* rest) parts))
          (t (push (if (= (mod rest 10) 0)
                       (svref *%cardinal-tens* (floor rest 10))
                       (concatenate 'string (svref *%cardinal-tens* (floor rest 10)) "-"
                                    (svref *%cardinal-ones* (mod rest 10))))
                   parts)))
    (%join-words (nreverse parts))))

(defun %join-words (words)
  (let ((text ""))
    (dolist (word words text)
      (setq text (if (string= text "") word (concatenate 'string text " " word))))))

(defun %cardinal (n)
  "The integer N in English words."
  (cond ((= n 0) "zero")
        ((minusp n) (concatenate 'string "minus " (%cardinal (- n))))
        (t (let ((groups nil) (scale 0))
             (loop (when (= n 0) (return))
                   (when (>= scale (length *%scale-names*))
                     (error "FORMAT: ~~R cannot write ~S in words" n))
                   (let ((group (mod n 1000)))
                     (when (> group 0)
                       (push (concatenate 'string (%words-below-thousand group) (svref *%scale-names* scale))
                             groups)))
                   (setq n (floor n 1000))
                   (setq scale (+ scale 1)))
             (%join-words groups)))))

(defun %ordinal (n)
  "The integer N as an English ordinal."
  (if (minusp n)
      (concatenate 'string "minus " (%ordinal (- n)))
      (let* ((rest (mod n 100))
             (high (- n rest))
             (prefix (if (> high 0) (%cardinal high) "")))
        (flet ((joined (word) (if (string= prefix "") word (concatenate 'string prefix " " word))))
          (cond ((= n 0) "zeroth")
                ((= rest 0) (concatenate 'string prefix "th"))
                ((< rest 20) (joined (svref *%ordinal-ones* rest)))
                ((= (mod rest 10) 0) (joined (svref *%ordinal-tens* (floor rest 10))))
                (t (joined (concatenate 'string (svref *%cardinal-tens* (floor rest 10)) "-"
                                        (svref *%ordinal-ones* (mod rest 10))))))))))

(defun %roman (n old)
  "N in Roman numerals; OLD for the old form, without subtraction."
  (unless (and (integerp n) (< 0 n (if old 5000 4000)))
    (error "FORMAT: ~~@R cannot write ~S in Roman numerals" n))
  (let ((text "")
        (values (if old
                    '((1000 . "M") (500 . "D") (100 . "C") (50 . "L") (10 . "X") (5 . "V") (1 . "I"))
                    '((1000 . "M") (900 . "CM") (500 . "D") (400 . "CD") (100 . "C") (90 . "XC")
                      (50 . "L") (40 . "XL") (10 . "X") (9 . "IX") (5 . "V") (4 . "IV") (1 . "I")))))
    (dolist (pair values text)
      (loop (when (< n (car pair)) (return))
            (setq text (concatenate 'string text (cdr pair)))
            (setq n (- n (car pair)))))))

;;; Floats. A float is taken in the shortest decimal that reads back as it,
;;; as the printer writes it: a string of digits and the position of the
;;; decimal point in them. Rounding to fewer digits rounds the exact value of
;;; the float, half away from zero.

(defun %float-digits (x)
  "The digits of the shortest decimal of the non-negative float X, as a
string, and the position of its decimal point."
  (if (zerop x)
      (values "0" 1)
      (multiple-value-bind (digits exponent) (%shortest-decimal x)
        (let ((text (princ-to-string digits)))
          (values text (+ (length text) exponent))))))

(defun %round-digits (digits point count &optional value (shift 0))
  "DIGITS, whose decimal point is at POINT, rounded to COUNT digits after the
point, half away from zero: the digits and the new position of the point.
When digits are dropped and VALUE is given, the non-negative number that the
digits stand for multiplied by 10 to the power SHIFT, the exact VALUE is
rounded, not the digits, so that a number is not rounded twice."
  (let ((keep (+ point count)))
    (cond ((>= keep (length digits)) (values digits point))
          (value
           (let ((scaled (floor (+ (* (rational value) (expt 10 (- count shift))) 1/2))))
             (if (zerop scaled)
                 (values "0" 1)
                 (let ((text (princ-to-string scaled)))
                   (values text (- (length text) count))))))
          ((< keep 0) (values "0" 1))
          ((= keep 0) (if (char< (char digits 0) #\5) (values "0" 1) (values "1" (+ point 1))))
          ((char< (char digits keep) #\5) (values (subseq digits 0 keep) point))
          (t (let ((rounded (princ-to-string (+ (parse-integer digits :end keep) 1))))
               (values rounded (if (> (length rounded) keep) (+ point 1) point)))))))

(defun %fixed-parts (digits point count)
  "The integer and fraction digits of DIGITS, with its point at POINT, with
COUNT digits after the point, or all of them when COUNT is NIL."
  (let* ((length (length digits))
         (integer (cond ((<= point 0) "")
                        ((>= point length) (concatenate 'string digits (make-string (- point length) :initial-element #\0)))
                        (t (subseq digits 0 point))))
         (fraction (cond ((>= point length) "")
                         ((>= point 0) (subseq digits point))
                         (t (concatenate 'string (make-string (- point) :initial-element #\0) digits)))))
    (when count
      (if (> (length fraction) count)
          (setq fraction (subseq fraction 0 count))
          (setq fraction (concatenate 'string fraction (make-string (- count (length fraction)) :initial-element #\0)))))
    (values (string-left-trim "0" integer) fraction)))

(defun %format-fixed-text (x w d k at)
  "The text of the float X in fixed format, without padding, or NIL when it
cannot be written in W columns."
  (multiple-value-bind (digits point) (%float-digits (abs x))
    (setq point (+ point (or k 0)))
    (let* ((sign (cond ((minusp (float-sign x)) "-") (at "+") (t "")))
           (count d))
      (when (and (null d) w)
        ;; As many digits after the point as the width allows.
        (let ((integer-length (max point 0)))
          (setq count (max 0 (- w (length sign) 1 integer-length)))))
      (multiple-value-bind (digits point) (if count (%round-digits digits point count (abs x) (- (or k 0))) (values digits point))
        (multiple-value-bind (integer fraction) (%fixed-parts digits point (and d count))
          (when (and (null d) (> (length fraction) 0))
            ;; Without trailing zeros.
            (setq fraction (string-right-trim "0" fraction)))
          (when (and (null d) (null w) (string= fraction "")) (setq fraction "0"))
          ;; Without D, one digit is written after the point even beyond the
          ;; width, so that the text is read as a float.
          (when (and (null d) w (string= fraction "")) (setq fraction "0"))
          (let ((text (concatenate 'string sign integer "." fraction)))
            ;; A zero before the point when it fits, or when nothing follows the
            ;; point.
            (when (and (string= integer "") (or (null w) (< (length text) w) (string= fraction "")))
              (setq text (concatenate 'string sign "0." fraction)))
            text))))))

(defun %format-fixed (stream x w d k overflowchar padchar at)
  "~F of X."
  (cond ((not (realp x)) (%write-padded stream (princ-to-string x) w 1 0 #\Space t))
        (t (let* ((x (if (floatp x) x (float x 1d0)))
                  (text (%format-fixed-text x w d k at)))
             (if (and w (> (length text) w) overflowchar)
                 (write-string (make-string w :initial-element overflowchar) stream)
                 (%write-padded stream text w 1 0 padchar t))))))

(defun %float-exponent-character (x)
  "The exponent marker that ~E writes for the float X by default: E for a float
of the format of *READ-DEFAULT-FLOAT-FORMAT*, otherwise the marker of its
format (CLHS 22.3.3.2)."
  (if (%default-float-format-p x) #\e #\d))

(defun %format-exponential (stream x w d e k overflowchar padchar exptchar at)
  "~E of X. Without D, as many digits as W allows are written after the
point, none if need be (CLHS 22.3.3.2)."
  (unless (realp x) (return-from %format-exponential (%write-padded stream (princ-to-string x) w 1 0 #\Space t)))
  (let ((x (if (floatp x) x (float x 1d0)))
        (k (or k 1)))
    (multiple-value-bind (text exponent-digits) (%exponential-text x d e k exptchar at w)
      (when (and (null d) w (> (length text) w))
        ;; Fewer digits after the point, down to none.
        (let ((fraction (- (length (%exponential-mantissa-digits x k)) (max k 0))))
          (loop for count downfrom (- fraction 1) to 0
                do (multiple-value-setq (text exponent-digits)
                     (%exponential-text x (+ count (max (- k 1) 0)) e k exptchar at w))
                until (<= (length text) w))))
      (if (and overflowchar (or (and w (> (length text) w)) (and e (> (length exponent-digits) e))))
          (write-string (make-string (or w (length text)) :initial-element overflowchar) stream)
          (%write-padded stream text w 1 0 padchar t)))))

(defun %exponential-mantissa-digits (x k)
  "The digits that ~E writes for X by default with scale factor K."
  (let ((digits (%float-digits (abs x))))
    (if (> (length digits) (if (> k 0) (+ k 1) 1))
        digits
        (make-string (if (> k 0) (+ k 1) 1) :initial-element #\0))))

(defun %exponential-text (x d e k exptchar at w)
  "The text of the float X in exponential format with D digits, or NIL for
the default, and the digits of its exponent."
  (let ((sign (cond ((minusp (float-sign x)) "-") (at "+") (t ""))))
    (multiple-value-bind (digits point) (%float-digits (abs x))
      (let* ((significant (cond (d (cond ((> k 0) (+ d 1)) ((= k 0) d) (t (+ d k))))
                                (t (max (length digits) (if (> k 0) (+ k 1) 1)))))
             (rounded-digits digits) (exponent 0))
        ;; Round to SIGNIFICANT digits, which may carry into one more.
        (multiple-value-bind (r p) (%round-digits digits 0 (max significant 0) (abs x) point)
          ;; A carry, as 0.97 to 1.0, makes one digit more, a trailing zero: the
          ;; point has moved, so the exponent counts it, and the digit goes.
          (setq rounded-digits (if (and (plusp significant) (> (length r) significant))
                                   (subseq r 0 significant)
                                   r))
          (setq exponent (- (+ point p) k)))
        (when (zerop x) (setq exponent 0))
        (let* ((padded (concatenate 'string rounded-digits
                                    (make-string (max 0 (- significant (length rounded-digits))) :initial-element #\0)))
               (mantissa (if (> k 0)
                             (concatenate 'string (subseq padded 0 (min k (length padded))) "."
                                          (cond ((> (length padded) k) (subseq padded k)) (d "") (t "0")))
                             (concatenate 'string "0." (make-string (- k) :initial-element #\0) padded)))
               (exponent-digits (princ-to-string (abs exponent)))
               (exponent-text (concatenate 'string (string (or exptchar (%float-exponent-character x)))
                                           (if (minusp exponent) "-" "+")
                                           (if (and e (< (length exponent-digits) e))
                                               (concatenate 'string (make-string (- e (length exponent-digits))
                                                                                 :initial-element #\0)
                                                            exponent-digits)
                                               exponent-digits)))
               (text (concatenate 'string sign mantissa exponent-text)))
          (when (and w (> (length text) w) (char= (char mantissa 0) #\0) (> k 0))
            (setq text (concatenate 'string sign (subseq mantissa 1) exponent-text)))
          (values text exponent-digits))))))

(defun %format-general (stream x w d e k overflowchar padchar exptchar at)
  "~G of X, by the rule of CLHS 22.3.3.3."
  (unless (realp x) (return-from %format-general (%write-padded stream (princ-to-string x) w 1 0 #\Space t)))
  (let ((x (if (floatp x) x (float x 1d0))))
    (multiple-value-bind (digits point) (%float-digits (abs x))
      (let* ((n (if (zerop x) 0 point))
             (ee (if e (+ e 2) 4))
             (ww (and w (- w ee)))
             (d (or d (max (length digits) (min n 7))))
             (dd (- d n)))
        (if (<= 0 dd d)
            (progn (%format-fixed stream x ww dd nil overflowchar padchar at)
                   (write-string (make-string ee :initial-element #\Space) stream))
            (%format-exponential stream x w d e k overflowchar padchar exptchar at))))))

(defun %format-monetary (stream x d n w padchar colon at)
  "~$ of X."
  (let* ((d (or d 2)) (n (or n 1)) (w (or w 0)) (padchar (or padchar #\Space)))
    (if (not (realp x))
        (%write-padded stream (princ-to-string x) w 1 0 #\Space t)
        (let* ((x (if (floatp x) x (float x 1d0)))
               (sign (cond ((minusp (float-sign x)) "-") (at "+") (t ""))))
          (multiple-value-bind (digits point) (%float-digits (abs x))
            (multiple-value-bind (digits point) (%round-digits digits point d (abs x))
              (multiple-value-bind (integer fraction) (%fixed-parts digits point d)
                (when (< (length integer) n)
                  (setq integer (concatenate 'string (make-string (- n (length integer)) :initial-element #\0)
                                             integer)))
                (let* ((body (concatenate 'string integer "." fraction))
                       (padding (max 0 (- w (length sign) (length body)))))
                  (if colon
                      (progn (write-string sign stream)
                             (write-string (make-string padding :initial-element padchar) stream))
                      (progn (write-string (make-string padding :initial-element padchar) stream)
                             (write-string sign stream)))
                  (write-string body stream)))))))))

;;; Interpretation

(defun %format-up-p (parameters)
  "Whether ~^ with PARAMETERS ends its construct. A parameter V whose value
is NIL counts as omitted."
  (setq parameters (remove nil parameters))
  (case (length parameters)
    ((0) (null *%format-arguments*))
    ((1) (eql (first parameters) 0))
    ((2) (eql (first parameters) (second parameters)))
    (t (and (<= (first parameters) (second parameters)) (<= (second parameters) (third parameters))))))

(defun %interpret (stream tokens)
  "Interprets TOKENS with the arguments of *%FORMAT-ARGUMENTS*. TOKENS may be a
function made by FORMATTER, which takes the arguments and returns those left
(CLHS 26, format control)."
  (if (functionp tokens)
      (setq *%format-arguments* (apply tokens stream *%format-arguments*))
      (dolist (token tokens)
        (if (stringp token)
            (write-string token stream)
            (%interpret-directive stream token)))))

(defun %interpret-to-string (tokens)
  (with-output-to-string (s) (%interpret s tokens)))

(defun %interpret-directive (stream directive)
  (let ((colon (%directive-colon directive)) (at (%directive-at directive)))
    (case (%directive-character directive)
      ((#\A #\S)
       (let* ((parameters (%resolve-parameters directive))
              (argument (%next-argument))
              (text (if (and colon (null argument))
                        (if (char= (%directive-character directive) #\A) "()" "()")
                        (if (char= (%directive-character directive) #\A)
                            (princ-to-string argument)
                            (prin1-to-string argument)))))
         (%write-padded stream text (first parameters) (second parameters) (third parameters)
                        (fourth parameters) at)))
      ((#\W)
       (let ((argument (%next-argument)))
         (cond ((and colon at) (write argument :stream stream :pretty t :level nil :length nil))
               (colon (write argument :stream stream :pretty t))
               (at (write argument :stream stream :level nil :length nil))
               (t (write argument :stream stream)))))
      ((#\D) (let ((parameters (%resolve-parameters directive)))
               (%format-integer stream (%next-argument) 10 parameters colon at)))
      ((#\B) (let ((parameters (%resolve-parameters directive)))
               (%format-integer stream (%next-argument) 2 parameters colon at)))
      ((#\O) (let ((parameters (%resolve-parameters directive)))
               (%format-integer stream (%next-argument) 8 parameters colon at)))
      ((#\X) (let ((parameters (%resolve-parameters directive)))
               (%format-integer stream (%next-argument) 16 parameters colon at)))
      ((#\R)
       (let ((parameters (%resolve-parameters directive)))
         (if (first parameters)
             (%format-integer stream (%next-argument) (first parameters) (rest parameters) colon at)
             (let ((argument (%next-argument)))
               (unless (integerp argument) (error 'type-error :datum argument :expected-type 'integer))
               (write-string (cond ((and colon at) (%roman argument t))
                                   (at (%roman argument nil))
                                   (colon (%ordinal argument))
                                   (t (%cardinal argument)))
                             stream)))))
      ((#\P)
       (when colon
         (setq *%format-arguments*
               (nthcdr (max 0 (- (length *%format-all*) (length *%format-arguments*) 1)) *%format-all*)))
       (let ((plural (not (eql (%next-argument) 1))))
         (write-string (if at (if plural "ies" "y") (if plural "s" "")) stream)))
      ((#\C)
       (let ((c (%next-argument)))
         (unless (characterp c) (error 'type-error :datum c :expected-type 'character))
         (cond (colon (write-string (if (and (graphic-char-p c) (char/= c #\Space))
                                        (string c)
                                        (char-name c))
                                    stream))
               (at (prin1 c stream))
               (t (write-char c stream)))))
      ((#\F)
       (let ((p (%resolve-parameters directive)))
         (%format-fixed stream (%next-argument) (first p) (second p) (third p) (fourth p) (fifth p) at)))
      ((#\E)
       (let ((p (%resolve-parameters directive)))
         (%format-exponential stream (%next-argument) (first p) (second p) (third p) (fourth p) (fifth p)
                              (sixth p) (seventh p) at)))
      ((#\G)
       (let ((p (%resolve-parameters directive)))
         (%format-general stream (%next-argument) (first p) (second p) (third p) (fourth p) (fifth p)
                          (sixth p) (seventh p) at)))
      ((#\$)
       (let ((p (%resolve-parameters directive)))
         (%format-monetary stream (%next-argument) (first p) (second p) (third p) (fourth p) colon at)))
      ((#\%) (dotimes (i (or (first (%resolve-parameters directive)) 1)) (terpri stream)))
      ((#\&) (let ((n (or (first (%resolve-parameters directive)) 1)))
               (when (> n 0)
                 (fresh-line stream)
                 (dotimes (i (- n 1)) (terpri stream)))))
      ((#\|) (dotimes (i (or (first (%resolve-parameters directive)) 1)) (write-char (code-char 12) stream)))
      ((#\~) (dotimes (i (or (first (%resolve-parameters directive)) 1)) (write-char #\~ stream)))
      ((#\T) (%format-tab stream (%resolve-parameters directive) colon at))
      ((#\_) (pprint-newline (cond ((and colon at) :mandatory) (colon :fill) (at :miser) (t :linear)) stream))
      ((#\I) (pprint-indent (if colon :current :block) (or (first (%resolve-parameters directive)) 0) stream))
      ((#\*)
       (let ((n (first (%resolve-parameters directive))))
         (cond (at (setq *%format-arguments* (nthcdr (or n 0) *%format-all*)))
               (colon (setq *%format-arguments*
                            (nthcdr (max 0 (- (length *%format-all*) (length *%format-arguments*) (or n 1)))
                                    *%format-all*)))
               (t (dotimes (i (or n 1)) (%next-argument))))))
      ((#\?)
       (let ((control (%next-argument)))
         (cond ((not at) (%format-control stream control (%next-argument)))
               ;; ~^ within the control ends only its processing (CLHS 22.3.7.6).
               (t (let ((*%format-up* (list 'indirection)))
                    (catch *%format-up*
                      (if (functionp control)
                          (setq *%format-arguments* (apply control stream *%format-arguments*))
                          (%interpret stream (%control-tokens control)))))))))
      ((#\/) (%format-call stream directive))
      ((#\^)
       (when (let ((parameters (%resolve-parameters directive)))
               (if (and colon (null (remove nil parameters)))
                   (null *%format-sublists-left*)
                   (%format-up-p parameters)))
         (throw (if colon *%format-up-outer* *%format-up*) nil)))
      ((#\() (%format-case stream directive))
      ((#\[) (%format-conditional stream directive))
      ((#\{) (%format-iteration stream directive))
      ((#\<) (if (and (%directive-close directive) (%directive-colon (%directive-close directive)))
                 (%format-logical-block stream directive)
                 (%format-justification stream directive)))
      (t (error "FORMAT: unknown directive ~~~A in ~S" (%directive-character directive) *%format-control*)))))

(defun %format-tab (stream parameters colon at)
  (let ((colnum (or (first parameters) 1)) (colinc (or (second parameters) 1))
        (kind (cond ((and colon at) :section-relative) (colon :section) (at :line-relative) (t :line))))
    ;; ~:T and ~:@T are PPRINT-TAB, which has no effect where pretty printing
    ;; is not in effect (CLHS 22.3.6.1, PPRINT-TAB).
    (cond ((%pretty-target-stream stream) (pprint-tab kind colnum colinc stream))
          (colon nil)
          (t (let ((spaces (%tab-spaces (if at :line-relative :line) (%output-column (%output-stream stream))
                                         colnum colinc)))
               (write-string (make-string spaces :initial-element #\Space) stream))))))

(defun %format-call (stream directive)
  "~/name/: calls the function NAME with the stream, the argument, the
modifiers and the parameters."
  (let* ((name (string-upcase (%directive-name directive)))
         (colon (position #\: name))
         (symbol (if colon
                     (let ((package (find-package (subseq name 0 colon))))
                       (unless package (error "FORMAT: no package ~S in ~~/~A/" (subseq name 0 colon) name))
                       (intern (subseq name (if (and (< (+ colon 1) (length name)) (char= (char name (+ colon 1)) #\:))
                                                (+ colon 2)
                                                (+ colon 1)))
                               package))
                     (intern name "COMMON-LISP-USER")))
         (parameters (%resolve-parameters directive))
         (argument (%next-argument)))
    (apply symbol stream argument (%directive-colon directive) (%directive-at directive) parameters)))

(defun %format-case (stream directive)
  "~(...~): the output of the clause, its case converted. The output made
before a ~^ that leaves the clause is written as well (CLHS 22.3.9.2)."
  (let ((buffer (make-string-output-stream)))
    (unwind-protect (%interpret buffer (first (%directive-clauses directive)))
      (write-string (%convert-case (get-output-stream-string buffer)
                                   (%directive-colon directive) (%directive-at directive))
                    stream))))

(defun %format-conditional (stream directive)
  (let* ((clauses (%directive-clauses directive))
         (separators (%directive-separators directive))
         (default (and separators (%directive-colon (car (last separators))) (car (last clauses)))))
    (cond ((%directive-colon directive)
           (%interpret stream (if (%next-argument) (second clauses) (first clauses))))
          ((%directive-at directive)
           (let ((argument (%next-argument)))
             (when argument
               (push argument *%format-arguments*)
               (%interpret stream (first clauses)))))
          (t
           (let* ((parameter (first (%resolve-parameters directive)))
                  (choice (or parameter (%next-argument))))
             (unless (integerp choice) (error 'type-error :datum choice :expected-type 'integer))
             (let ((clause (if (and (>= choice 0) (< choice (- (length clauses) (if default 1 0))))
                               (nth choice clauses)
                               default)))
               (%interpret stream clause)))))))

(defun %format-iteration (stream directive)
  (let* ((limit (first (%resolve-parameters directive)))
         (body (first (%directive-clauses directive)))
         (body (if (eq (%directive-name directive) :empty)
                   (let ((control (%next-argument)))
                     (if (functionp control) control (%control-tokens control)))
                   body))
         (once (%directive-colon (%directive-close directive)))
         (sublists (%directive-colon directive))
         (items (if (%directive-at directive) *%format-arguments* (%next-argument)))
         (*%format-all* (if (or sublists (%directive-at directive)) *%format-all* items))
         (count 0)
         (outer (list 'iteration)))
    (when (and (%directive-at directive) (not sublists) *%format-pop*)
      ;; In a logical block, the remaining arguments are the list of the block,
      ;; taken by pprint-pop.
      (catch outer
        (let ((*%format-up* outer))
          (loop (when (and limit (>= count limit)) (return))
                (when (and (null *%format-arguments*) (not (and once (= count 0)))) (return))
                (%interpret stream body)
                (setq count (+ count 1)))))
      (return-from %format-iteration nil))
    (catch outer
      (loop
        (when (and limit (>= count limit)) (return))
        (when (and (null items) (not (and once (= count 0)))) (return))
        (if sublists
            (let* ((arguments (pop items))
                   (*%format-arguments* arguments) (*%format-all* arguments) (*%format-pop* nil)
                   (*%format-up* (list 'step)) (*%format-up-outer* outer)
                   (*%format-sublists-left* items))
              (catch *%format-up* (%interpret stream body)))
            (let ((*%format-arguments* items) (*%format-pop* nil) (*%format-up* outer))
              (unwind-protect (%interpret stream body)
                (setq items *%format-arguments*))))
        (setq count (+ count 1))))
    (when (%directive-at directive) (setq *%format-arguments* items))))

(defun %fill-tokens (tokens)
  "TOKENS with a fill-style conditional newline after each group of blanks in
their literal text, as ~:@> requires, also within the clauses of the directives
among them other than logical blocks and justifications, as ansi-test expects
and SBCL 2.2.9 does (CLHS 22.3.5.2)."
  (let ((result nil))
    (dolist (token tokens (nreverse result))
      (cond ((stringp token)
             (let ((start 0))
               (loop (let ((blank (position #\Space token :start start)))
                       (when (null blank) (push (subseq token start) result) (return))
                       (let ((end (or (position #\Space token :start blank :test-not #'char=) (length token))))
                         (push (subseq token start end) result)
                         (push (make-%directive :character #\_ :colon t) result)
                         (setq start end))))))
            ((and (%directive-p token) (%directive-clauses token)
                  (not (char= (%directive-character token) #\<)))
             ;; A copy, since the tokens of a control string are kept.
             (push (make-%directive :character (%directive-character token)
                                    :parameters (%directive-parameters token)
                                    :colon (%directive-colon token) :at (%directive-at token)
                                    :start (%directive-start token)
                                    :clauses (mapcar #'%fill-tokens (%directive-clauses token))
                                    :separators (%directive-separators token)
                                    :close (%directive-close token) :name (%directive-name token))
                   result))
            (t (push token result))))))

(defun %clause-text (tokens)
  "The literal text of TOKENS, the prefix or suffix of a logical block, which
may not contain directives (CLHS 22.3.5.2)."
  (unless (every #'stringp tokens)
    (error "FORMAT: the prefix or suffix of ~~<...~~:> holds a directive in ~S" *%format-control*))
  (apply #'concatenate 'string tokens))

(defun %format-logical-block (stream directive)
  "~<prefix~;body~;suffix~:>: a logical block whose list is the argument, or
all the remaining arguments with @."
  (let* ((clauses (%directive-clauses directive))
         (separators (%directive-separators directive))
         (body-index (if (cdr clauses) 1 0))
         (parens (%directive-colon directive))
         (prefix (cond ((cdr clauses) (%clause-text (first clauses))) (parens "(") (t "")))
         (per-line (and separators (%directive-at (first separators))))
         (suffix (cond ((cddr clauses) (%clause-text (third clauses))) (parens ")") (t "")))
         (body (nth body-index clauses))
         (body (if (%directive-at (%directive-close directive)) (%fill-tokens body) body))
         (list (if (%directive-at directive)
                   (prog1 *%format-arguments* (setq *%format-arguments* nil))
                   (%next-argument))))
    (%pprint-logical-block stream list (if per-line nil prefix) (if per-line prefix nil) suffix
                           (lambda (pretty object)
                             (let* ((tag (list 'block)) (count 0)
                                    (*%format-arguments* object) (*%format-all* object)
                                    (*%format-up* tag) (*%format-up-outer* tag)
                                    (*%format-pop*
                                      (lambda ()
                                        (if (%pprint-pop-exit-p *%format-arguments* count pretty t)
                                            (throw tag nil)
                                            (progn (setq count (+ count 1))
                                                   (if (consp *%format-arguments*) (pop *%format-arguments*) nil))))))
                               (catch tag (%interpret pretty body)))))))

(defun %format-justification (stream directive)
  "~mincol,colinc,minpad,padchar<...~>: the segments justified in a field."
  (let* ((parameters (%resolve-parameters directive))
         (mincol (or (first parameters) 0)) (colinc (or (second parameters) 1))
         (minpad (or (third parameters) 0)) (padchar (or (fourth parameters) #\Space))
         (clauses (%directive-clauses directive))
         (separators (%directive-separators directive))
         (overflow-separator (and separators (%directive-colon (first separators)) (first separators)))
         (overflow (and overflow-separator (%interpret-to-string (first clauses))))
         (segments nil))
    (let ((*%format-up* (list 'justification)))
      (catch *%format-up*
        (dolist (clause (if overflow-separator (rest clauses) clauses))
          (push (%interpret-to-string clause) segments))))
    (setq segments (nreverse segments))
    (let* ((gaps (+ (max 0 (- (length segments) 1))
                    (if (%directive-colon directive) 1 0)
                    (if (%directive-at directive) 1 0)))
           (left-only (= gaps 0))
           (gaps (max gaps 1))
           (total (apply #'+ (mapcar #'length segments)))
           ;; MINPAD applies to the gaps between segments and around them; a
           ;; single segment padded on the left has none, as SBCL 2.2.9 pads it
           ;; and ansi-test expects.
           (width (let ((w (max mincol (+ total (* (if left-only 0 gaps) minpad)))))
                    (if (> w mincol) (+ mincol (* colinc (ceiling (- w mincol) (max colinc 1)))) w)))
           (padding (- width total)))
      (when overflow
        (let ((spare (or (first (%resolve-parameters overflow-separator)) 0))
              (line (or (second (%resolve-parameters overflow-separator))
                        (or *print-right-margin* *print-right-margin-default*))))
          (when (> (+ (%output-column (%output-stream stream)) width spare) line)
            (write-string overflow stream))))
      (flet ((pad (i)
               ;; The Ith gap of GAPS takes its share of PADDING, the
               ;; remainder going to the last gaps.
               (let ((share (+ (floor padding gaps) (if (>= i (- gaps (mod padding gaps))) 1 0))))
                 (write-string (make-string share :initial-element padchar) stream))))
        (let ((gap 0))
          (when (or left-only (%directive-colon directive)) (pad gap) (setq gap (+ gap 1)))
          (let ((first t))
            (dolist (segment segments)
              (unless first (pad gap) (setq gap (+ gap 1)))
              (setq first nil)
              (write-string segment stream)))
          (when (and (%directive-at directive) (not left-only)) (pad gap)))))))

;;; The entry points

(defun %format-control (stream control arguments)
  "Interprets CONTROL, a string or a function from FORMATTER, with ARGUMENTS on
STREAM; returns the arguments not used."
  (if (functionp control)
      (apply control stream arguments)
      (let ((*%format-arguments* arguments) (*%format-all* arguments) (*%format-pop* nil)
            (*%format-control* control)
            (*%format-up* (list 'format)) (*%format-up-outer* nil))
        (catch *%format-up* (%interpret stream (%control-tokens control)))
        *%format-arguments*)))

(defun format (destination control &rest arguments)
  "Writes ARGUMENTS under CONTROL, a control string or a function from
FORMATTER, to DESTINATION: a stream, T for *STANDARD-OUTPUT*, a string with a
fill pointer, or NIL for a new string, which is returned."
  (cond ((null destination)
         (with-output-to-string (s) (%format-control s control arguments)))
        ((stringp destination)
         (let ((text (with-output-to-string (s) (%format-control s control arguments))))
           (dotimes (i (length text)) (vector-push-extend (char text i) destination))
           nil))
        ((eq destination t) (%format-control *standard-output* control arguments) nil)
        (t (%format-control (%output-stream destination) control arguments) nil)))

(defmacro formatter (control)
  "A function of a stream and arguments that interprets the control string
CONTROL with them and returns the arguments it did not use."
  (let ((stream (gensym "STREAM")) (arguments (gensym "ARGUMENTS")))
    `(lambda (,stream &rest ,arguments) (%format-control ,stream ,control ,arguments))))

;;; Indentation styles for code in the initial pprint dispatch table, written
;;; with the directives of logical blocks.

(defun %pprint-style (control)
  "A pprint dispatch function that prints a list by CONTROL."
  (lambda (stream list) (format stream control list)))

(set-pprint-dispatch '(cons (member defun defmacro define-compiler-macro defgeneric))
                     (%pprint-style "~:<~^~W~^ ~@_~:I~W~^ ~:_~:/pprint-fill/~1I~@{ ~_~W~}~:>")
                     -5 *%initial-pprint-dispatch*)
(set-pprint-dispatch '(cons (member let let* symbol-macrolet))
                     (%pprint-style "~:<~^~W~^ ~@_~:<~@{~:<~^~W~@{ ~_~W~}~:>~^ ~_~}~:>~1I~@{~^ ~_~W~}~:>")
                     -5 *%initial-pprint-dispatch*)
(set-pprint-dispatch '(cons (member progn prog1 prog2 locally unwind-protect))
                     (%pprint-style "~:<~^~W~1I~@{ ~_~W~}~:>")
                     -5 *%initial-pprint-dispatch*)
(set-pprint-dispatch '(cons (member block when unless dolist dotimes catch lambda))
                     (%pprint-style "~:<~^~W~^ ~@_~W~1I~@{ ~_~W~}~:>")
                     -5 *%initial-pprint-dispatch*)
(setq *print-pprint-dispatch* (copy-pprint-dispatch nil))
