;;;; 07-printer.lisp
;;;; Output streams, the printer, and FORMAT.
;;;;
;;;; Copyright (c) 2026 The EigenLisp Contributors. MIT License.
;;;;
;;;; Streams are structures: a stream to a file descriptor, or a stream that
;;;; collects characters into a string. The printer prints with escapes or
;;;; without, in any base, without pretty printing or circularity detection.
;;;; Double floats print as the shortest decimal that reads back as the same
;;;; double, with the exponent marker D, since *READ-DEFAULT-FLOAT-FORMAT* is
;;;; SINGLE-FLOAT.

;;; Output streams: slot 0 is the file descriptor or the list of characters
;;; written, most recent first; slot 1 is the column.

(defun %make-fd-stream (descriptor)
  (let ((stream (%make-structure 'fd-stream 2)))
    (%structure-set stream 0 descriptor)
    (%structure-set stream 1 0)
    stream))
(defun make-string-output-stream ()
  (let ((stream (%make-structure 'string-output-stream 2)))
    (%structure-set stream 0 nil)
    (%structure-set stream 1 0)
    stream))
(defun streamp (object)
  (member (%structure-type object) '(fd-stream string-output-stream string-input-stream)))
(defun output-stream-p (stream) (member (%structure-type stream) '(fd-stream string-output-stream)))
(defun get-output-stream-string (stream)
  (let ((string (coerce (reverse (%structure-ref stream 0)) 'string)))
    (%structure-set stream 0 nil)
    string))

(defvar *standard-output* (%make-fd-stream 1))
(defvar *error-output* (%make-fd-stream 2))
(defvar *trace-output* *standard-output*)
(defvar *terminal-io* *standard-output*)

(defun %output-stream (designator)
  (cond ((null designator) *standard-output*)
        ((eq designator t) *terminal-io*)
        (t designator)))

(defun %utf-8-octets (code)
  (cond ((< code 128) (list code))
        ((< code 2048) (list (logior 192 (ash code -6)) (logior 128 (logand code 63))))
        ((< code 65536) (list (logior 224 (ash code -12)) (logior 128 (logand (ash code -6) 63))
                              (logior 128 (logand code 63))))
        (t (list (logior 240 (ash code -18)) (logior 128 (logand (ash code -12) 63))
                 (logior 128 (logand (ash code -6) 63)) (logior 128 (logand code 63))))))

(defun write-string (string &optional stream &key (start 0) end)
  "Writes the characters of STRING from START to END to STREAM."
  (let* ((stream (%output-stream stream))
         (string (if (and (= start 0) (null end)) string (subseq string start end)))
         (newline (position #\Newline string :from-end t)))
    (if (eq (%structure-type stream) 'fd-stream)
        (let ((octets (%list-to-octets (mapcan (lambda (c) (%utf-8-octets (char-code c)))
                                               (coerce string 'list)))))
          (%write-octets (%structure-ref stream 0) octets 0 (length octets)))
        (dotimes (i (length string))
          (%structure-set stream 0 (cons (char string i) (%structure-ref stream 0)))))
    (%structure-set stream 1 (if newline
                                 (- (length string) newline 1)
                                 (+ (%structure-ref stream 1) (length string))))
    string))

(defun write-char (character &optional stream)
  (write-string (string character) stream)
  character)
(defun terpri (&optional stream) (write-char #\Newline stream) nil)
(defun fresh-line (&optional stream)
  (if (= (%structure-ref (%output-stream stream) 1) 0) nil (progn (terpri stream) t)))
(defun write-line (string &optional stream) (write-string string stream) (terpri stream) string)
(defun finish-output (&optional stream) nil)
(defun force-output (&optional stream) nil)

(defmacro with-output-to-string ((variable) &body body)
  `(let ((,variable (make-string-output-stream)))
     ,@body
     (get-output-stream-string ,variable)))

;;; The printer

(defvar *print-escape* t)
(defvar *print-base* 10)
(defvar *print-radix* nil)
(defvar *print-readably* nil)
(defvar *print-pretty* nil)
(defvar *print-circle* nil)
(defvar *print-case* :upcase)
(defvar *print-level* nil)
(defvar *print-length* nil)
(defvar *print-array* t)
(defvar *print-gensym* t)
(defvar *print-lines* nil)
(defvar *print-miser-width* nil)
(defvar *print-right-margin* nil)
;;; The pretty printer is not yet part of Core; its dispatch table is NIL.
(defvar *print-pprint-dispatch* nil)
(defvar *read-default-float-format* 'single-float)

(defun %write-integer (integer base stream)
  (when (minusp integer) (write-char #\- stream))
  (let ((n (abs integer)) (digits nil))
    (if (= base 10)
        (setq digits (%decimal-digits n))
        (loop (multiple-value-bind (q r) (truncate n base)
                (push r digits)
                (setq n q)
                (when (zerop n) (return)))))
    (dolist (d digits) (write-char (digit-char d base) stream))))

;;; Double floats

;;; The sign, the integer significand and the binary exponent of the finite,
;;; nonzero double X, so that X is significand times two to the exponent.
(defun %decode-double (x)
  (let* ((high (%double-high-bits x))
         (low (%double-low-bits x))
         (biased (logand (ash high -20) 2047))
         (fraction (logior (ash (logand high 1048575) 32) low)))
    (values (if (= (logand high 2147483648) 0) 1 -1)
            (if (= biased 0) fraction (logior fraction 4503599627370496))
            (if (= biased 0) -1074 (- biased 1075)))))

;;; The shortest decimal significand D and exponent E such that D times ten to
;;; the power E reads back as the positive double X.
(defun %shortest-decimal (x)
  (multiple-value-bind (sign significand exponent) (%decode-double x)
    (let* ((numerator (if (>= exponent 0) (ash significand exponent) significand))
           (denominator (if (>= exponent 0) 1 (ash 1 (- exponent))))
           (e10 (floor (* (- (integer-length numerator) (integer-length denominator)) 30103)
                       100000)))
      ;; Adjust E10 so that ten to E10 is not above X and ten to E10 + 1 is.
      (loop (cond ((< (* numerator (if (< e10 0) (expt 10 (- e10)) 1))
                      (* denominator (if (> e10 0) (expt 10 e10) 1)))
                   (setq e10 (- e10 1)))
                  ((>= (* numerator (if (< (+ e10 1) 0) (expt 10 (- (+ e10 1))) 1))
                       (* denominator (if (> (+ e10 1) 0) (expt 10 (+ e10 1)) 1)))
                   (setq e10 (+ e10 1)))
                  (t (return))))
      (do ((k 1 (+ k 1)))
          ((> k 17) (error "No decimal reads back as" x))
        (let* ((scale (- (- k 1) e10))
               (scaled-numerator (* numerator (if (> scale 0) (expt 10 scale) 1)))
               (scaled-denominator (* denominator (if (< scale 0) (expt 10 (- scale)) 1)))
               (digits (round scaled-numerator scaled-denominator)))
          (when (%reads-back-p digits scale significand exponent)
            (return (values digits (- scale)))))))))

(defun %reads-back-p (digits scale significand exponent)
  "Whether DIGITS times ten to the power of minus SCALE reads back as the
positive double of SIGNIFICAND and EXPONENT: whether it lies within half a
unit in the last place of the double, or on that bound when SIGNIFICAND is
even, since reading rounds to the nearest double, ties to even. The bound
below is half as far when the double is the least of its binade."
  (let* ((denominator (if (>= exponent 0) 1 (ash 1 (- exponent))))
         (numerator (if (>= exponent 0) (ash significand exponent) significand))
         ;; Each quantity is multiplied by four times DENOMINATOR, so that the
         ;; half units are integers.
         (up (if (>= exponent 0) (ash 1 (+ exponent 1)) 2))
         (down (if (and (= significand 4503599627370496) (> exponent -1074)) (ash up -1) up))
         (power (expt 10 (abs scale)))
         (value (* 4 denominator digits (if (< scale 0) power 1)))
         (x (* 4 numerator (if (> scale 0) power 1)))
         (up (* up (if (> scale 0) power 1)))
         (down (* down (if (> scale 0) power 1)))
         (even (evenp significand)))
    (if (>= value x)
        (if even (<= (- value x) up) (< (- value x) up))
        (if even (<= (- x value) down) (< (- x value) down)))))

;;; The exponent marker of a printed float (CLHS 22.1.3.1.3): none in fixed
;;; notation, and E in scientific notation, when the format of the float is
;;; that of *READ-DEFAULT-FLOAT-FORMAT*; otherwise the marker of its format.
;;; Core has one float type, the double, which each of the four float type
;;; names denotes (CLHS 12.1.4.2), so every float of Core has the default
;;; format of reading.
(defun %default-float-format-p (x)
  "Whether the float X has the format of *READ-DEFAULT-FLOAT-FORMAT*."
  (declare (ignore x))
  (and (member *read-default-float-format* '(short-float single-float double-float long-float)) t))

(defun %write-double (x stream)
  (cond ((%double-equal x (%double-from-fixnum 0))
         (when (/= (logand (%double-high-bits x) 2147483648) 0) (write-char #\- stream))
         (write-string (if (%default-float-format-p x) "0.0" "0.0d0") stream))
        ((not (%double-equal x x)) (write-string "#<double-float quiet NaN>" stream))
        ((= (logand (ash (%double-high-bits x) -20) 2047) 2047)
         (write-string (if (minusp x) "#.double-float-negative-infinity"
                           "#.double-float-positive-infinity")
                       stream))
        (t
         (when (minusp x) (write-char #\- stream))
         (multiple-value-bind (digits exponent) (%shortest-decimal (abs x))
           (let* ((text (with-output-to-string (s) (%write-integer digits 10 s)))
                  (count (length text))
                  (point (+ count exponent)))
             ;; POINT is the position of the decimal point in TEXT.
             (if (and (> point -3) (<= point 7))
                 (progn
                   (cond ((<= point 0)
                          (write-string "0." stream)
                          (dotimes (i (- point)) (write-char #\0 stream))
                          (write-string text stream))
                         ((>= point count)
                          (write-string text stream)
                          (dotimes (i (- point count)) (write-char #\0 stream))
                          (write-string ".0" stream))
                         (t (write-string (subseq text 0 point) stream)
                            (write-char #\. stream)
                            (write-string (subseq text point) stream)))
                   (unless (%default-float-format-p x) (write-string "d0" stream)))
                 (progn
                   (write-char (char text 0) stream)
                   (write-char #\. stream)
                   (write-string (if (= count 1) "0" (subseq text 1)) stream)
                   (write-char (if (%default-float-format-p x) #\e #\d) stream)
                   (%write-integer (- point 1) 10 stream))))))))

;;; Symbols

(defun %symbol-name-needs-escape-p (name)
  (or (= (length name) 0)
      (%parse-number name *read-base*)
      (every (lambda (c) (char= c #\.)) name)
      (some (lambda (c)
              (or (lower-case-p c)
                  (member (char-code c) '(32 9 10 13 40 41 39 96 44 34 59 124 92 58))))
            name)))

(defun %write-symbol-name (name stream)
  (if (and (or *print-escape* *print-readably*) (%symbol-name-needs-escape-p name))
      (progn (write-char #\| stream)
             (dotimes (i (length name))
               (let ((c (char name i)))
                 (when (member c '(#\| #\\)) (write-char #\\ stream))
                 (write-char c stream)))
             (write-char #\| stream))
      (write-string name stream)))

(defun %write-symbol (symbol stream)
  (let ((name (symbol-name symbol))
        (package (symbol-package symbol)))
    (when (or *print-escape* *print-readably*)
      (cond ((null package) (when (or *print-gensym* *print-readably*) (write-string "#:" stream)))
            ((eq package *keyword-package*) (write-char #\: stream))
            ((eq (find-symbol name *package*) symbol))
            (t (%write-symbol-name (package-name package) stream)
               (write-string (if (eq (nth-value 1 (find-symbol name package)) :external) ":" "::")
                             stream))))
    (%write-symbol-name name stream)))

;;; Characters and strings

(defun char-name (character)
  "The name of CHARACTER, or NIL. Every non-graphic character has one (CLHS,
CHAR-NAME): its standard or semi-standard name (CLHS 13.1.7), or else its
abbreviation among the formal name aliases of Unicode (plan decision 2.16).
Names are capitalized, as CLHS 13.1.7 spells the standard ones: Space,
Newline, Rubout, and so Soh."
  (let ((name (car (rassoc (char-code character) *character-names*))))
    (and name (string-capitalize name))))

(defun %write-character (character stream)
  (if (or *print-escape* *print-readably*)
      (let ((name (and (not (graphic-char-p character)) (char-name character))))
        (write-string "#\\" stream)
        ;; A graphic character, Space among them, is written as itself (CLHS
        ;; 22.1.3.2); a non-graphic character by its name.
        (cond (name (write-string name stream))
              (t (write-char character stream))))
      (write-char character stream)))

(defun string-capitalize (designator)
  (let ((string (string-downcase designator)) (start t))
    (dotimes (i (length string) string)
      (let ((c (char string i)))
        (when (and start (alpha-char-p c)) (setf (char string i) (char-upcase c)))
        (setq start (not (alphanumericp c)))))))

(defun %write-string-object (string stream)
  ;; A string of element type NIL has no characters to print: the error is
  ;; signaled before any output (plan decision 2.13).
  (when (and (> (length string) 0) (eq (%storage-kind string) :nothing))
    (%nil-element-error string))
  (if (or *print-escape* *print-readably*)
      (progn (write-char #\" stream)
             (dotimes (i (length string))
               (let ((c (char string i)))
                 (when (member c '(#\" #\\)) (write-char #\\ stream))
                 (write-char c stream)))
             (write-char #\" stream))
      (write-string string stream)))

;;; Conses and vectors

(defun %output-list (list stream level)
  (cond ((and (eq (car list) 'quote) (consp (cdr list)) (null (cddr list)))
         (write-char #\' stream) (%output-object (cadr list) stream level))
        ((and (eq (car list) 'function) (consp (cdr list)) (null (cddr list)))
         (write-string "#'" stream) (%output-object (cadr list) stream level))
        (t
         (write-char #\( stream)
         (let ((count 0))
           (loop (when (and (%print-length) (>= count (%print-length)))
                   (write-string "..." stream) (return))
                 (%output-object (car list) stream (+ level 1))
                 (setq count (+ count 1))
                 (setq list (cdr list))
                 (cond ((null list) (return))
                       ((or (atom list) (and *%circle-table* (%circle-shared-p list)))
                        (write-string " . " stream) (%output-object list stream (+ level 1))
                        (return))
                       (t (write-char #\Space stream)))))
         (write-char #\) stream))))

(defun %check-array-readable (array)
  "Signals PRINT-NOT-READABLE when *PRINT-READABLY* is true and ARRAY is not of
element type T, since #( and #nA read as arrays of element type T, which would
not be similar to ARRAY (CLHS 22.1.3.7, 22.1.3.8)."
  (when (and *print-readably* (not (eq (array-element-type array) t)))
    (error 'print-not-readable :object array)))

(defun %output-vector (vector stream level)
  (%check-array-readable vector)
  (write-string "#(" stream)
  (dotimes (i (length vector))
    (unless (= i 0) (write-char #\Space stream))
    (when (and (%print-length) (>= i (%print-length)))
      (write-string "..." stream)
      (return))
    (%output-object (aref vector i) stream (+ level 1)))
  (write-char #\) stream))

(defun %dimensions-hidden-p (dimensions)
  "Whether a dimension of zero in DIMENSIONS is followed by one that is not."
  (cond ((null dimensions) nil)
        ((and (eql (car dimensions) 0) (some #'plusp (cdr dimensions))) t)
        (t (%dimensions-hidden-p (cdr dimensions)))))

;;; An array of a rank other than 1: #nA and its elements as nested lists.
(defun %output-array (array stream level)
  (%check-array-readable array)
  ;; After a dimension of zero, #nA cannot show the later dimensions, which
  ;; are read back as zero.
  (when (and *print-readably* (%dimensions-hidden-p (array-dimensions array)))
    (error 'print-not-readable :object array))
  (let ((dimensions (array-dimensions array)) (index 0))
    (write-char #\# stream)
    (%write-integer (length dimensions) 10 stream)
    (write-char #\A stream)
    (if (null dimensions)
        (%output-object (row-major-aref array 0) stream level)
        (labels ((walk (dimensions level)
                   (if (null dimensions)
                       (progn (%output-object (row-major-aref array index) stream level)
                              (setq index (+ index 1)))
                       (if (and (%print-level) (>= level (%print-level)))
                           (progn (write-char #\# stream)
                                  (setq index (+ index (reduce #'* dimensions))))
                           (progn
                             (write-char #\( stream)
                             (dotimes (i (car dimensions))
                               (unless (= i 0) (write-char #\Space stream))
                               (when (and (%print-length) (>= i (%print-length)))
                                 (write-string "..." stream)
                                 (setq index (+ index (* (- (car dimensions) i) (reduce #'* (cdr dimensions)))))
                                 (return))
                               (walk (cdr dimensions) (+ level 1)))
                             (write-char #\) stream))))))
          (walk dimensions level)))))

;;; Other objects print unreadably.
(defun %write-unreadable (object stream)
  (when *print-readably* (error 'print-not-readable :object object))
  (write-string "#<" stream)
  (cond ((functionp object) (write-string "FUNCTION" stream))
        ((hash-table-p object)
         (write-string "HASH-TABLE :TEST " stream)
         (%write-symbol (hash-table-test object) stream)
         (write-string " :COUNT " stream)
         (%write-integer (hash-table-count object) 10 stream))
        ((packagep object)
         (write-string "PACKAGE " stream)
         (%write-string-object (package-name object) stream))
        ((%structure-p object)
         (let ((*print-escape* t)) (%write-symbol (%structure-type object) stream)))
        (t (write-string "OBJECT" stream)))
  (write-string ">" stream))

;;; Prints OBJECT. Instances of classes are printed by PRINT-OBJECT once CLOS
;;; is defined, through the hook *PRINT-OBJECT-HOOK*.
(defvar *print-object-hook* nil)

;;; The pretty printer (25-pretty.lisp) sets the hook *%PRETTY-HOOK*, of the
;;; object, the stream and the depth, and the circularity functions that
;;; *%CIRCLE-TABLE* enables. *%PRINT-DEPTH* is the depth in lists and logical
;;; blocks of an object printed by WRITE from within a printing function.
(defvar *%pretty-hook* nil)
(defvar *%print-depth* 0)
(defvar *%circle-table* nil)

;;; The limits of abbreviation in force: none when *PRINT-READABLY* is true
;;; (CLHS 22.1.3; *PRINT-READABLY*).
(defun %print-level () (and (not *print-readably*) *print-level*))
(defun %print-length () (and (not *print-readably*) *print-length*))
(defun %print-lines () (and (not *print-readably*) *print-lines*))

;;; Objects with components, which *PRINT-LEVEL* abbreviates (CLHS 22.1.3).
(defun %componentp (object)
  (or (consp object)
      (and (arrayp object) (not (stringp object)) (not (bit-vector-p object)))
      (and (%structure-p object) (typep object 'structure-object))))

(defun %output-object (object stream &optional (level *%print-depth*))
  (cond ((and *print-circle* (null *%circle-table*) (%circle-candidate-p object))
         (%output-with-circle object stream level))
        ((and *%circle-table* (%circle-candidate-p object) (%circle-reference object stream)))
        ((and (%print-level) (>= level (%print-level)) (%componentp object)) (write-char #\# stream))
        ((and *%pretty-hook* (funcall *%pretty-hook* object stream level)))
        ((and *print-object-hook*
              (let ((*%print-depth* (+ level 1))) (funcall *print-object-hook* object stream))))
        ((integerp object)
         (when (and *print-radix* (/= *print-base* 10))
           (write-string (case *print-base* (2 "#b") (8 "#o") (16 "#x") (t "#")) stream)
           (unless (member *print-base* '(2 8 16))
             (%write-integer *print-base* 10 stream)
             (write-char #\r stream)))
         (%write-integer object *print-base* stream)
         (when (and *print-radix* (= *print-base* 10)) (write-char #\. stream)))
        ((ratiop object)
         ;; A ratio in radix 10 with *PRINT-RADIX* is written #10r (CLHS 22.1.3.2).
         (when *print-radix*
           (write-string (case *print-base* (2 "#b") (8 "#o") (16 "#x") (t "#")) stream)
           (unless (member *print-base* '(2 8 16))
             (%write-integer *print-base* 10 stream)
             (write-char #\r stream)))
         (%write-integer (numerator object) *print-base* stream)
         (write-char #\/ stream)
         (%write-integer (denominator object) *print-base* stream))
        ((double-float-p object) (%write-double object stream))
        ((complexp object)
         (write-string "#C(" stream)
         (%output-object (realpart object) stream level)
         (write-char #\Space stream)
         (%output-object (imagpart object) stream level)
         (write-char #\) stream))
        ((symbolp object) (%write-symbol object stream))
        ((characterp object) (%write-character object stream))
        ((stringp object) (%write-string-object object stream))
        ((consp object) (%output-list object stream level))
        ((and (arrayp object) (not *print-array*) (not *print-readably*)) (%write-unreadable object stream))
        ((bit-vector-p object)
         (write-string "#*" stream)
         (dotimes (i (length object)) (write-char (if (eql (aref object i) 1) #\1 #\0) stream)))
        ((vectorp object) (%output-vector object stream level))
        ((arrayp object) (%output-array object stream level))
        (t (%write-unreadable object stream)))
  object)

(defun write (object &key (stream *standard-output*) (escape *print-escape*) (base *print-base*)
                          (radix *print-radix*) (readably *print-readably*) (pretty *print-pretty*)
                          (level *print-level*) (length *print-length*) (case *print-case*)
                          (circle *print-circle*) (array *print-array*) (gensym *print-gensym*)
                          (lines *print-lines*) (miser-width *print-miser-width*)
                          (right-margin *print-right-margin*) (pprint-dispatch *print-pprint-dispatch*))
  "Prints OBJECT to STREAM under the printer variables given."
  (let ((*print-escape* escape) (*print-base* base) (*print-radix* radix)
        (*print-readably* readably) (*print-pretty* pretty) (*print-level* level)
        (*print-length* length) (*print-case* case) (*print-circle* circle) (*print-array* array)
        (*print-gensym* gensym) (*print-lines* lines) (*print-miser-width* miser-width)
        (*print-right-margin* right-margin) (*print-pprint-dispatch* pprint-dispatch))
    (%output-object object (%output-stream stream))))

(defmacro with-standard-io-syntax (&body body)
  "Evaluates BODY with the printer and reader variables bound to their standard
values (CLHS, WITH-STANDARD-IO-SYNTAX). The readtable is a copy of the standard
readtable, so that BODY cannot modify the standard readtable itself."
  `(let ((*package* (find-package "COMMON-LISP-USER"))
         (*print-array* t) (*print-base* 10) (*print-case* :upcase) (*print-circle* nil)
         (*print-escape* t) (*print-gensym* t) (*print-length* nil) (*print-level* nil)
         (*print-lines* nil) (*print-miser-width* nil) (*print-pprint-dispatch* nil)
         (*print-pretty* nil) (*print-radix* nil) (*print-readably* t) (*print-right-margin* nil)
         (*read-base* 10) (*read-default-float-format* 'single-float) (*read-eval* t)
         (*read-suppress* nil) (*readtable* (copy-readtable nil)))
     ,@body))

(defun prin1 (object &optional stream) (write object :stream stream :escape t))
(defun princ (object &optional stream)
  "Prints OBJECT without escapes: *PRINT-ESCAPE* and *PRINT-READABLY* are false
(CLHS PRINC)."
  (write object :stream stream :escape nil :readably nil))
(defun print (object &optional stream)
  (terpri stream) (prin1 object stream) (write-char #\Space stream) object)
(defun pprint (object &optional stream) (terpri stream) (prin1 object stream) (values))
(defun write-to-string (object &rest options)
  (with-output-to-string (s) (apply #'write object :stream s options)))
(defun prin1-to-string (object) (with-output-to-string (s) (prin1 object s)))
(defun princ-to-string (object) (with-output-to-string (s) (princ object s)))

;;; FORMAT: the directives ~A ~S ~D ~B ~O ~X ~C ~F ~P ~T ~% ~& ~| ~~, ~{ ~} with
;;; ~^, ~[ ~; ~] with ~:[, ~( ~), and ~* with its : and @ forms, with numeric
;;; parameters for column widths and the : and @ modifiers where they apply.

(defun format (destination control &rest arguments)
  "Writes ARGUMENTS under the control string CONTROL to DESTINATION: a
stream, T for *STANDARD-OUTPUT*, or NIL for a new string."
  (if (null destination)
      (with-output-to-string (s) (%format s control arguments))
      (progn (%format (%output-stream destination) control arguments) nil)))

;;; Parses a directive at INDEX, just after a tilde; returns the parameters,
;;; whether : and @ were given, the directive character and the next index.
(defun %parse-directive (control index)
  (let ((parameters nil) (colon nil) (at nil))
    (loop (let ((c (char control index)))
            (cond ((digit-char-p c)
                   (let ((end (or (position-if-not #'digit-char-p control :start index)
                                  (length control))))
                     (push (parse-integer control :start index :end end) parameters)
                     (setq index end)))
                  ((char= c #\') (push (char control (+ index 1)) parameters) (setq index (+ index 2)))
                  ((char= c #\,) (setq index (+ index 1)))
                  ((char= c #\:) (setq colon t) (setq index (+ index 1)))
                  ((char= c #\@) (setq at t) (setq index (+ index 1)))
                  (t (return (values (nreverse parameters) colon at (char-upcase c) (+ index 1)))))))))

;;; The index of the directive that closes the one opened before START.
(defun %matching-directive (control start close)
  (let ((depth 0) (index start))
    (loop (let ((tilde (position #\~ control :start index)))
            (unless tilde (error "Unmatched directive in" control))
            (multiple-value-bind (parameters colon at directive next) (%parse-directive control (+ tilde 1))
              (cond ((and (= depth 0) (char= directive close)) (return (values tilde next)))
                    ((member directive '(#\{ #\[ #\()) (setq depth (+ depth 1)))
                    ((member directive '(#\} #\] #\))) (setq depth (- depth 1))))
              (setq index next))))))

(defun %pad (string width left stream)
  (let ((padding (max 0 (- (or width 0) (length string)))))
    (unless left (dotimes (i padding) (write-char #\Space stream)))
    (write-string string stream)
    (when left (dotimes (i padding) (write-char #\Space stream)))))

;;; The column at which STREAM writes next, when it is known; otherwise 0.
(defun %output-column (stream)
  (let ((column (%structure-ref stream 1)))
    (if (integerp column) column 0)))

;;; The text of a ~( directive, converted as its modifiers say (CLHS 22.3.8.1).
(defun %convert-case (text colon at)
  (cond ((and colon at) (string-upcase text))
        (colon (string-capitalize text))
        (at (let* ((text (string-downcase text))
                   (first (position-if #'alpha-char-p text)))
              (when first (setf (char text first) (char-upcase (char text first))))
              text))
        (t (string-downcase text))))

;;; Interprets CONTROL with ARGUMENTS; returns the arguments not used. ALL is
;;; the whole list of arguments of CONTROL, from which ~:* and ~@* count.
;;; Signals :ESCAPE by throwing when ~^ finds no arguments left.
(defun %format (stream control arguments &optional (all arguments))
  (let ((index 0) (length (length control)))
    (loop
      (when (>= index length) (return arguments))
      (let ((tilde (or (position #\~ control :start index) length)))
        (write-string control stream :start index :end tilde)
        (when (>= tilde length) (return arguments))
        (multiple-value-bind (parameters colon at directive next) (%parse-directive control (+ tilde 1))
          (setq index next)
          (case directive
            ((#\A) (%pad (princ-to-string (pop arguments)) (car parameters) (not at) stream))
            ((#\S) (%pad (prin1-to-string (pop arguments)) (car parameters) (not at) stream))
            ((#\D #\B #\O #\X)
             (let* ((argument (pop arguments))
                    (text (if (integerp argument)
                              (write-to-string argument :base (cdr (assoc directive '((#\D . 10) (#\B . 2)
                                                                                     (#\O . 8) (#\X . 16))))
                                               :radix nil :escape nil)
                              (princ-to-string argument))))
               (when (and at (integerp argument) (>= argument 0)) (setq text (concatenate 'string "+" text)))
               (%pad text (car parameters) nil stream)))
            ((#\F) (%pad (let* ((x (pop arguments))
                                 (text (princ-to-string (if (integerp x) (float x) x))))
                            ;; Without the exponent marker of a double.
                            (if (and (> (length text) 2) (string= (subseq text (- (length text) 2)) "d0"))
                                (subseq text 0 (- (length text) 2))
                                text))
                         (car parameters) nil stream))
            ((#\C) (let ((c (pop arguments))) (if colon (write-string (or (char-name c) (string c)) stream)
                                                  (if at (prin1 c stream) (write-char c stream)))))
            ((#\%) (dotimes (i (or (car parameters) 1)) (terpri stream)))
            ((#\&) (fresh-line stream))
            ((#\|) (write-char (code-char 12) stream))
            ((#\~) (write-char #\~ stream))
            ((#\*) (cond (at (setq arguments (nthcdr (or (car parameters) 0) all)))
                         (colon (setq arguments (nthcdr (max 0 (- (length all) (length arguments)
                                                                  (or (car parameters) 1)))
                                                        all)))
                         (t (dotimes (i (or (car parameters) 1)) (pop arguments)))))
            ((#\P) (when colon
                     (setq arguments (nthcdr (max 0 (- (length all) (length arguments) 1)) all)))
                   (let ((plural (not (eql (pop arguments) 1))))
                     (write-string (if at (if plural "ies" "y") (if plural "s" "")) stream)))
            ((#\T) (let ((column (%output-column stream))
                         (first (or (car parameters) 1))
                         (increment (or (cadr parameters) 1)))
                     (dotimes (i (if at
                                     (let ((end (+ column first)))
                                       (+ first (if (> increment 0) (mod (- end) increment) 0)))
                                     (cond ((< column first) (- first column))
                                           ((> increment 0) (- increment (mod (- column first) increment)))
                                           (t 0))))
                       (write-char #\Space stream))))
            ((#\()
             (multiple-value-bind (close after) (%matching-directive control next #\))
               (let ((text (make-string-output-stream)))
                 (setq arguments (%format text (subseq control next close) arguments all))
                 (write-string (%convert-case (get-output-stream-string text) colon at) stream)
                 (setq index after))))
            ((#\^) (when (null arguments) (throw '%format-escape arguments)))
            ((#\{)
             (multiple-value-bind (close after) (%matching-directive control next #\})
               (let ((body (subseq control next close))
                     (items (if at arguments (pop arguments))))
                 (catch '%format-escape
                   (loop (when (null items) (return))
                         (setq items (if colon
                                         (progn (catch '%format-escape (%format stream body (pop items)))
                                                items)
                                         (%format stream body items)))))
                 (when at (setq arguments nil))
                 (setq index after))))
            ((#\[)
             (multiple-value-bind (close after) (%matching-directive control next #\])
               (let* ((clauses (%split-clauses (subseq control next close)))
                      (choice (if colon
                                  (if (pop arguments) 1 0)
                                  (or (car parameters) (pop arguments)))))
                 (let ((clause (nth choice clauses)))
                   (when clause (setq arguments (%format stream clause arguments all))))
                 (setq index after))))
            (t (error "Unsupported FORMAT directive:" directive))))))))

;;; The clauses of a ~[ directive, separated by ~; at its own depth.
(defun %split-clauses (text)
  (let ((clauses nil) (start 0) (index 0) (depth 0))
    (loop (let ((tilde (position #\~ text :start index)))
            (unless tilde (push (subseq text start) clauses) (return (nreverse clauses)))
            (multiple-value-bind (parameters colon at directive next) (%parse-directive text (+ tilde 1))
              (cond ((member directive '(#\[ #\{ #\()) (setq depth (+ depth 1)))
                    ((member directive '(#\] #\} #\))) (setq depth (- depth 1)))
                    ((and (= depth 0) (char= directive #\;))
                     (push (subseq text start tilde) clauses)
                     (setq start next)))
              (setq index next))))))
