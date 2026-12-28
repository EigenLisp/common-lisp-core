;;;; 22-streams.lisp
;;;; Broadcast, concatenated, echo and synonym streams (CLHS 21.1.1).
;;;;
;;;; Copyright (c) 2026 The EigenLisp Contributors. MIT License.
;;;;
;;;; These are streams of 12-streams.lisp with four more kinds. Slot 13 holds
;;;; the input streams of a concatenated stream, not yet exhausted, the input
;;;; stream of an echo stream, or the symbol of a synonym stream; slot 14 holds
;;;; the output streams of a broadcast stream or the output stream of an echo
;;;; stream. The functions of 12-streams.lisp that dispatch on the kind are
;;;; redefined here to follow these streams to their components. The end of
;;;; this file gives binary file streams elements of more than one octet.

(defun make-broadcast-stream (&rest streams)
  "A stream whose output goes to each of STREAMS."
  (dolist (stream streams)
    (unless (and (streamp stream) (output-stream-p stream))
      (error 'type-error :datum stream :expected-type '(and stream (satisfies output-stream-p)))))
  (%make-stream :broadcast :direction :output :output streams
                           :element-type (if streams (stream-element-type (car (last streams))) t)))
(defun broadcast-stream-streams (stream) (%structure-ref stream 14))

(defun make-concatenated-stream (&rest streams)
  "A stream that reads from each of STREAMS in turn."
  (dolist (stream streams)
    (unless (and (streamp stream) (input-stream-p stream))
      (error 'type-error :datum stream :expected-type '(and stream (satisfies input-stream-p)))))
  (%make-stream :concatenated :direction :input :input streams
                              :element-type (if streams (stream-element-type (car streams)) t)))
(defun concatenated-stream-streams (stream) (%structure-ref stream 13))

(defun make-echo-stream (input-stream output-stream)
  "A stream that reads from INPUT-STREAM, writing what it reads to
OUTPUT-STREAM, and writes to OUTPUT-STREAM."
  (%make-stream :echo :direction :io :input input-stream :output output-stream
                      :element-type (stream-element-type input-stream)))
(defun echo-stream-input-stream (stream) (%structure-ref stream 13))
(defun echo-stream-output-stream (stream) (%structure-ref stream 14))

(defun make-synonym-stream (symbol)
  "A stream that is the value of the dynamic variable SYMBOL whenever it is used."
  (unless (symbolp symbol) (error 'type-error :datum symbol :expected-type 'symbol))
  (%make-stream :synonym :direction :io :input symbol))
(defun synonym-stream-symbol (stream) (%structure-ref stream 13))

(defun %synonym-target (stream)
  "STREAM, or the stream it is a synonym of, followed through synonyms."
  (loop (unless (eq (%stream-kind stream) :synonym) (return stream))
        (setq stream (symbol-value (%structure-ref stream 13)))))

(defun input-stream-p (stream)
  (let ((stream (%synonym-target (%check-stream stream))))
    (and (member (%structure-ref stream 2) '(:input :io)) t)))
(defun output-stream-p (stream)
  (let ((stream (%synonym-target (%check-stream stream))))
    (and (member (%structure-ref stream 2) '(:output :io)) t)))
(defun stream-element-type (stream) (%structure-ref (%synonym-target (%check-stream stream)) 12))

(defun %output-stream (designator)
  "The stream that output to DESIGNATOR is written to: a two-way, echo or
synonym stream is followed to its output stream."
  (let ((stream (cond ((null designator) *standard-output*)
                      ((eq designator t) *terminal-io*)
                      (t designator))))
    (loop (case (%stream-kind (%check-stream stream))
            ((:two-way :echo) (setq stream (%structure-ref stream 14)))
            ((:synonym) (setq stream (%synonym-target stream)))
            (t (return stream))))))

(defun %input-stream (designator)
  "The stream that input from DESIGNATOR is read from: a two-way or synonym
stream is followed to its input stream."
  (let ((stream (cond ((null designator) *standard-input*)
                      ((eq designator t) *terminal-io*)
                      (t designator))))
    (loop (case (%stream-kind (%check-stream stream))
            ((:two-way) (setq stream (%structure-ref stream 13)))
            ((:synonym) (setq stream (%synonym-target stream)))
            (t (return stream))))))

(defun write-string (string &optional stream &key (start 0) end)
  "Writes the characters of STRING from START to END to STREAM."
  (let* ((stream (%check-open (%output-stream stream)))
         (text (if (and (= start 0) (null end)) string (subseq string start end)))
         (newline (position #\Newline text :from-end t)))
    (case (%stream-kind stream)
      ((:fd) (%write-all (%structure-ref stream 1) (%string-octets text nil)))
      ((:string-output)
       (dotimes (i (length text)) (%structure-set stream 4 (cons (char text i) (%structure-ref stream 4)))))
      ((:broadcast) (dolist (component (%structure-ref stream 14)) (write-string text component)))
      ((:pretty) (%pretty-write stream text))
      (t (error 'type-error :datum stream :expected-type '(satisfies output-stream-p))))
    (%structure-set stream 3 (if newline
                                 (- (length text) newline 1)
                                 (+ (%structure-ref stream 3) (length text))))
    string))

(defun %stream-read-code (stream)
  "The code of the next character of STREAM, or -1 at its end."
  (let ((pushback (%structure-ref stream 8)))
    (if pushback
        (progn (%structure-set stream 8 (cdr pushback)) (car pushback))
        (case (%stream-kind stream)
          ((:seed)
           (let ((octet (%read-octet)))
             (if (< octet 0) -1 (%decode-utf-8 octet #'%read-octet))))
          ((:fd)
           (let ((octet (%stream-read-octet stream)))
             (if (< octet 0) -1 (%decode-utf-8 octet (lambda () (%stream-read-octet stream))))))
          ((:string-input)
           (let ((position (%structure-ref stream 6)))
             (if (>= position (%structure-ref stream 7))
                 -1
                 (progn (%structure-set stream 6 (+ position 1))
                        (char-code (char (%structure-ref stream 9) position))))))
          ((:concatenated)
           (loop (let ((streams (%structure-ref stream 13)))
                   (when (null streams) (return -1))
                   (let ((code (%stream-read-code (%input-stream (car streams)))))
                     (when (>= code 0) (return code))
                     (%structure-set stream 13 (cdr streams))))))
          ((:echo)
           (let ((code (%stream-read-code (%input-stream (%structure-ref stream 13)))))
             (when (>= code 0) (write-char (code-char code) (%structure-ref stream 14)))
             code))
          ((:two-way :synonym) (%stream-read-code (%input-stream stream)))
          (t (error 'type-error :datum stream :expected-type '(satisfies input-stream-p)))))))

(defun listen (&optional stream)
  "Whether a character is available from STREAM without waiting."
  (let ((stream (%input-stream stream)))
    (or (and (%structure-ref stream 8) t)
        (case (%stream-kind stream)
          ((:string-input) (< (%structure-ref stream 6) (%structure-ref stream 7)))
          ;; The buffer of a file stream is filled, without waiting, to see
          ;; whether the file has more.
          ((:fd) (or (< (%structure-ref stream 6) (%structure-ref stream 7))
                     (and (%structure-ref stream 11)
                          (>= (%stream-read-octet stream) 0)
                          (progn (%structure-set stream 6 (- (%structure-ref stream 6) 1)) t))))
          ((:concatenated) (some #'listen (%structure-ref stream 13)))
          ((:echo) (listen (%structure-ref stream 13)))
          (t nil)))))

(defun peek-char (&optional peek-type stream (eof-error-p t) eof-value recursive-p)
  "The next character of STREAM that PEEK-TYPE accepts, left to be read: the
next one when PEEK-TYPE is NIL, the next that is not whitespace when it is T,
or the next equal to it when it is a character. An echo stream echoes the
characters skipped but not the one returned, which is echoed when it is read."
  (declare (ignore recursive-p))
  (let* ((stream (%input-stream stream))
         (echo (and (eq (%stream-kind stream) :echo) (null (%structure-ref stream 8)) stream))
         (source (if echo (%input-stream (%structure-ref echo 13)) stream)))
    (loop (let ((code (%stream-read-code source)))
            (cond ((< code 0) (return (%end-of-file stream eof-error-p eof-value)))
                  ((or (null peek-type)
                       (and (eq peek-type t) (not (%whitespace-code-p code)))
                       (and (characterp peek-type) (= code (char-code peek-type))))
                   (%stream-unread-code source code)
                   (return (code-char code)))
                  (echo (write-char (code-char code) (%structure-ref echo 14))))))))

(defun fresh-line (&optional stream)
  "Writes a newline to STREAM unless it is at the start of a line; returns
whether it wrote one."
  (let ((target (%output-stream stream)))
    (if (= (%output-column target) 0) nil (progn (terpri stream) t))))

;;; Binary streams of integers (CLHS OPEN, READ-BYTE, WRITE-BYTE). A file
;;; stream whose element type is a subtype of INTEGER stores each element in
;;; the octets that its type needs, least significant first, in two's
;;; complement when the type has negative integers. READ-BYTE, WRITE-BYTE, the
;;; sequence functions, FILE-LENGTH and FILE-POSITION count in elements.

(defun %integer-type-width (low high)
  "The octets of an element of the integers from LOW to HIGH, and whether
they are signed."
  (if (< low 0)
      (values (ceiling (+ 1 (max (integer-length low) (integer-length high))) 8) t)
      (values (max 1 (ceiling (integer-length high) 8)) nil)))

(defun %byte-format (element-type)
  "The octets of each element of a stream of ELEMENT-TYPE, and whether they
are signed; NIL for a stream of characters."
  (let ((name (if (consp element-type) (car element-type) element-type))
        (size (and (consp element-type) (cdr element-type) (cadr element-type))))
    (case name
      ((bit) (values 1 nil))
      ((unsigned-byte) (values (if (integerp size) (max 1 (ceiling size 8)) 1) nil))
      ((signed-byte) (values (if (integerp size) (max 1 (ceiling size 8)) 1) t))
      ((mod) (%integer-type-width 0 (- size 1)))
      ((integer)
       (let ((low (if (consp element-type) (cadr element-type) '*))
             (high (if (consp element-type) (caddr element-type) '*)))
         (when (consp low) (setq low (+ (car low) 1)))
         (when (consp high) (setq high (- (car high) 1)))
         (if (and (integerp low) (integerp high))
             (%integer-type-width low high)
             (values 8 t))))
      ;; A union of integer types takes the width of its least and greatest
      ;; elements.
      ((or)
       (multiple-value-bind (low high) (%integer-type-bounds element-type)
         (if low (%integer-type-width low high) nil)))
      (t nil))))

(defun %integer-type-bounds (type)
  "The least and greatest integers of the integer TYPE, given by BIT, MOD,
UNSIGNED-BYTE, SIGNED-BYTE, a bounded INTEGER or a union of these; NIL when
TYPE is none of them."
  (let ((name (if (consp type) (car type) type))
        (arguments (if (consp type) (cdr type) nil)))
    (case name
      ((bit) (values 0 1))
      ((mod) (values 0 (- (car arguments) 1)))
      ((unsigned-byte) (if (integerp (car arguments)) (values 0 (- (ash 1 (car arguments)) 1)) nil))
      ((signed-byte) (if (integerp (car arguments))
                         (values (- (ash 1 (- (car arguments) 1))) (- (ash 1 (- (car arguments) 1)) 1))
                         nil))
      ((integer)
       (let ((low (car arguments)) (high (cadr arguments)))
         (when (consp low) (setq low (+ (car low) 1)))
         (when (consp high) (setq high (- (car high) 1)))
         (if (and (integerp low) (integerp high)) (values low high) nil)))
      ((or)
       (let ((bounds (mapcar (lambda (type) (multiple-value-list (%integer-type-bounds type))) arguments)))
         (if (and bounds (every #'car bounds))
             (values (reduce #'min (mapcar #'first bounds)) (reduce #'max (mapcar #'second bounds)))
             nil)))
      (t nil))))

(defun %stream-byte-format (stream)
  "The octets of each element of the binary STREAM, and whether they are
signed; 1 and NIL for a stream that is not of integers."
  (multiple-value-bind (octets signed) (%byte-format (stream-element-type stream))
    (if octets (values octets signed) (values 1 nil))))

(defun read-byte (stream &optional (eof-error-p t) eof-value)
  "The next element of the binary STREAM, or the end of file as EOF-ERROR-P and
EOF-VALUE say. A concatenated stream reads from its streams in turn, and an echo
stream echoes what it reads to its output stream."
  (let ((source (%input-stream (%check-open stream))) (end (list nil)))
    (case (%stream-kind source)
      ((:concatenated)
       (loop (let ((streams (%structure-ref source 13)))
               (when (null streams) (return-from read-byte (%end-of-file stream eof-error-p eof-value)))
               (let ((byte (read-byte (car streams) nil end)))
                 (unless (eq byte end) (return-from read-byte byte))
                 (%structure-set source 13 (cdr streams))))))
      ((:echo)
       (let ((byte (read-byte (%structure-ref source 13) nil end)))
         (when (eq byte end) (return-from read-byte (%end-of-file stream eof-error-p eof-value)))
         (write-byte byte (%structure-ref source 14))
         (return-from read-byte byte)))
      (t (setq stream source))))
  (multiple-value-bind (octets signed) (%stream-byte-format (%check-open stream))
    (let ((value 0))
      (dotimes (index octets)
        (let ((octet (%stream-read-octet stream)))
          (when (< octet 0)
            (return-from read-byte (%end-of-file stream eof-error-p eof-value)))
          (setq value (+ value (ash octet (* 8 index))))))
      (if (and signed (>= value (ash 1 (- (* 8 octets) 1))))
          (- value (ash 1 (* 8 octets)))
          value))))

(defun write-byte (byte stream)
  "Writes the integer BYTE to the binary STREAM; returns BYTE. A broadcast stream
writes it to each of its streams."
  (let ((target (%output-stream (%check-open stream))))
    (when (eq (%stream-kind target) :broadcast)
      (dolist (output (%structure-ref target 14)) (write-byte byte output))
      (return-from write-byte byte))
    (setq stream target))
  (let ((octets (%stream-byte-format (%check-open stream))))
    (%write-all (%structure-ref stream 1)
                (%list-to-octets (loop for index below octets collect (ldb (byte 8 (* 8 index)) byte))))
    byte))

(defun read-sequence (sequence stream &key (start 0) end)
  "Reads elements of STREAM into SEQUENCE from START to END; returns the index
of the first element not read."
  (let ((stream (%input-stream stream))
        (end (%end sequence start end))
        (index start))
    (let ((binary (%byte-format (stream-element-type stream))))
      (loop (when (>= index end) (return index))
            (let ((element (if binary (read-byte stream nil nil) (read-char stream nil nil))))
              (unless element (return index))
              (setf (elt sequence index) element)
              (setq index (+ index 1)))))))

(defun write-sequence (sequence stream &key (start 0) end)
  "Writes the elements of SEQUENCE from START to END to STREAM; returns
SEQUENCE."
  (let ((stream (%output-stream stream))
        (elements (subseq sequence start (%end sequence start end))))
    (multiple-value-bind (octets signed) (%byte-format (stream-element-type stream))
      (cond ((and (eql octets 1) (not signed) (eq (%stream-kind stream) :fd))
             (%write-all (%structure-ref stream 1) (coerce elements '(vector (unsigned-byte 8)))))
            (octets (map nil (lambda (element) (write-byte element stream)) elements))
            (t (write-string (coerce elements 'string) stream))))
    sequence))

(let ((octet-length (symbol-function 'file-length))
      (octet-position (symbol-function 'file-position)))
  (fset 'file-length
        (lambda (stream)
          (let ((length (funcall octet-length stream)))
            (and length (values (floor length (%stream-byte-format stream)))))))
  (fset 'file-position
        (lambda (stream &optional position)
          (if (not (eq (%stream-kind stream) :fd))
              (if position (funcall octet-position stream position) (funcall octet-position stream))
              (let ((octets (%stream-byte-format stream)))
                (cond ((null position)
                       (let ((at (funcall octet-position stream)))
                         (and at (values (floor at octets)))))
                      ((eq position :start) (funcall octet-position stream 0))
                      ((eq position :end)
                       (funcall octet-position stream (* octets (file-length stream))))
                      (t (funcall octet-position stream (* octets position)))))))))

;;; Stream designators and composite streams. The functions that take a stream
;;; designator signal a TYPE-ERROR for any other object; the components of a
;;; two-way stream are checked; a broadcast stream answers FILE-LENGTH and
;;; FILE-POSITION from its last component, or with 0 when it has none (CLHS,
;;; MAKE-BROADCAST-STREAM).

(defun clear-input (&optional stream)
  "Clears the pending input of the stream designated by STREAM; Core keeps none."
  (%input-stream stream)
  nil)
(defun finish-output (&optional stream)
  "Completes the output to the stream designated by STREAM, which Core writes at once."
  (%output-stream stream)
  nil)
(defun force-output (&optional stream)
  "Starts the output to the stream designated by STREAM, which Core writes at once."
  (%output-stream stream)
  nil)
(defun clear-output (&optional stream)
  "Discards the pending output to the stream designated by STREAM; Core keeps none."
  (%output-stream stream)
  nil)

(defun make-two-way-stream (input output)
  "A stream that reads from INPUT and writes to OUTPUT."
  (unless (and (streamp input) (input-stream-p input))
    (error 'type-error :datum input :expected-type '(and stream (satisfies input-stream-p))))
  (unless (and (streamp output) (output-stream-p output))
    (error 'type-error :datum output :expected-type '(and stream (satisfies output-stream-p))))
  (%make-stream :two-way :direction :io :input input :output output))

(let ((file-length (symbol-function 'file-length))
      (file-position (symbol-function 'file-position)))
  (fset 'file-length
        (lambda (stream)
          (when (and (streamp stream) (eq (%stream-kind stream) :synonym))
            (setq stream (%synonym-target stream)))
          (if (and (streamp stream) (eq (%stream-kind stream) :broadcast))
              (let ((last (car (last (%structure-ref stream 14)))))
                (if last (file-length last) 0))
              (funcall file-length stream))))
  (fset 'file-position
        (lambda (stream &optional (position nil position-p))
          (when (and (streamp stream) (eq (%stream-kind stream) :synonym))
            (setq stream (%synonym-target stream)))
          (if (and (streamp stream) (eq (%stream-kind stream) :broadcast))
              (let ((last (car (last (%structure-ref stream 14)))))
                (cond (last (if position-p (file-position last position) (file-position last)))
                      (position-p nil)
                      (t 0)))
              (if position-p (funcall file-position stream position) (funcall file-position stream))))))
