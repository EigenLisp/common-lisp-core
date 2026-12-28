;;;; 12-streams.lisp
;;;; Streams: files, the standard streams, strings and two-way streams.
;;;;
;;;; Copyright (c) 2026 The EigenLisp Contributors. MIT License.
;;;;
;;;; A stream is a structure of type STREAM. Its slots: 0 the kind (:FD, :SEED,
;;;; :STRING-INPUT, :STRING-OUTPUT or :TWO-WAY), 1 the file descriptor, 2 the
;;;; direction, 3 the column of output, 4 the characters written to a string
;;;; stream, most recent first, 5 the buffer of input octets, 6 and 7 the next
;;;; and the end position in it or in the string, 8 the codes of characters
;;;; put back, 9 the string read, 10 whether it is open, 11 its pathname, 12
;;;; its element type, 13 and 14 the input and output streams of a two-way
;;;; stream.
;;;;
;;;; The streams of 07-printer.lisp are replaced here; the standard input is
;;;; read through the buffer of the seed, as the reader has read it so far.
;;;; Character streams encode and decode UTF-8.

(defun %make-stream (kind &key descriptor (direction :input) string pathname (element-type 'character)
                                input output)
  (let ((stream (%make-structure 'stream 15)))
    (%structure-set stream 0 kind)
    (%structure-set stream 1 descriptor)
    (%structure-set stream 2 direction)
    (%structure-set stream 3 0)
    (%structure-set stream 4 nil)
    (%structure-set stream 5 (if (eq kind :fd) (%make-octet-buffer 4096) nil))
    (%structure-set stream 6 0)
    (%structure-set stream 7 (if string (length string) 0))
    (%structure-set stream 8 nil)
    (%structure-set stream 9 string)
    (%structure-set stream 10 t)
    (%structure-set stream 11 pathname)
    (%structure-set stream 12 element-type)
    (%structure-set stream 13 input)
    (%structure-set stream 14 output)
    stream))

(defun %stream-kind (stream) (%structure-ref stream 0))
(defun streamp (object) (eq (%structure-type object) 'stream))
(defun %check-stream (object)
  (unless (streamp object) (error 'type-error :datum object :expected-type 'stream))
  object)
(defun input-stream-p (stream) (and (member (%structure-ref (%check-stream stream) 2) '(:input :io)) t))
(defun output-stream-p (stream) (and (member (%structure-ref (%check-stream stream) 2) '(:output :io)) t))
(defun open-stream-p (stream) (and (%structure-ref (%check-stream stream) 10) t))
(defun interactive-stream-p (stream) (%check-stream stream) nil)
(defun stream-element-type (stream) (%structure-ref (%check-stream stream) 12))

(defun make-string-output-stream (&key (element-type 'character))
  (%make-stream :string-output :direction :output :element-type element-type))
(defun get-output-stream-string (stream)
  "The characters written to STREAM since it was made or this was last called,
as a string of the element type of STREAM: a string of element type NIL holds
none (plan decision 2.13)."
  (let ((string (if (and (null (%structure-ref stream 4)) (null (%structure-ref stream 12)))
                    (make-array 0 :element-type nil)
                    (coerce (reverse (%structure-ref stream 4)) 'string))))
    (%structure-set stream 4 nil)
    string))
(defun make-string-input-stream (string &optional (start 0) end)
  (let ((stream (%make-stream :string-input :string string)))
    (%structure-set stream 6 start)
    (%structure-set stream 7 (or end (length string)))
    stream))
(defun make-two-way-stream (input output)
  (%make-stream :two-way :direction :io :input input :output output))
(defun two-way-stream-input-stream (stream) (%structure-ref stream 13))
(defun two-way-stream-output-stream (stream) (%structure-ref stream 14))

(defvar *standard-input* (%make-stream :seed :descriptor 0))

;;; Output

(defun %output-stream (designator)
  (let ((stream (cond ((null designator) *standard-output*)
                      ((eq designator t) *terminal-io*)
                      (t designator))))
    (if (eq (%stream-kind (%check-stream stream)) :two-way) (%structure-ref stream 14) stream)))

(defun %check-open (stream)
  (unless (%structure-ref (%check-stream stream) 10) (error 'stream-error :stream stream))
  stream)

(defun write-string (string &optional stream &key (start 0) end)
  "Writes the characters of STRING from START to END to STREAM."
  (let* ((stream (%check-open (%output-stream stream)))
         (text (if (and (= start 0) (null end)) string (subseq string start end)))
         (newline (position #\Newline text :from-end t)))
    (case (%stream-kind stream)
      ((:fd) (%write-all (%structure-ref stream 1) (%string-octets text nil)))
      ((:string-output)
       (dotimes (i (length text)) (%structure-set stream 4 (cons (char text i) (%structure-ref stream 4)))))
      (t (error "Not an output stream:" stream)))
    (%structure-set stream 3 (if newline
                                 (- (length text) newline 1)
                                 (+ (%structure-ref stream 3) (length text))))
    string))

(defun write-char (character &optional stream) (write-string (string character) stream) character)
(defun terpri (&optional stream) (write-char #\Newline stream) nil)
(defun fresh-line (&optional stream)
  (if (= (%structure-ref (%output-stream stream) 3) 0) nil (progn (terpri stream) t)))
(defun %output-column (stream)
  (let ((column (%structure-ref stream 3)))
    (if (integerp column) column 0)))
(defun write-line (string &optional stream &key (start 0) end)
  (write-string string stream :start start :end end) (terpri stream) string)
(defun finish-output (&optional stream) nil)
(defun force-output (&optional stream) nil)
(defun clear-output (&optional stream) nil)

(defun write-byte (byte stream)
  (%write-all (%structure-ref (%check-open stream) 1) (%list-to-octets (list byte)))
  byte)
(defun write-sequence (sequence stream &key (start 0) end)
  (let ((stream (%output-stream stream)))
    (if (equal (stream-element-type stream) '(unsigned-byte 8))
        (%write-all (%structure-ref stream 1) (coerce (subseq sequence start end) '(vector (unsigned-byte 8))))
        (write-string (coerce (subseq sequence start end) 'string) stream))
    sequence))

;;; Input

(defun %input-stream (designator)
  (let ((stream (cond ((null designator) *standard-input*)
                      ((eq designator t) *terminal-io*)
                      (t designator))))
    (if (eq (%stream-kind (%check-stream stream)) :two-way) (%structure-ref stream 13) stream)))

;;; The next octet of a stream of :FD kind, or -1 at the end of the file.
(defun %stream-read-octet (stream)
  (let ((position (%structure-ref stream 6)) (end (%structure-ref stream 7)))
    (when (>= position end)
      (let ((count (%read-into (%structure-ref stream 1) (%structure-ref stream 5) 0 4096)))
        (%structure-set stream 6 0)
        (%structure-set stream 7 count)
        (setq position 0 end count)))
    (if (>= position end)
        -1
        (progn (%structure-set stream 6 (+ position 1))
               (aref (%structure-ref stream 5) position)))))

(defun %decode-utf-8 (first next-octet)
  (let ((count (cond ((< first 128) 0) ((< first 224) 1) ((< first 240) 2) (t 3)))
        (code (cond ((< first 128) first) ((< first 224) (logand first 31))
                    ((< first 240) (logand first 15)) (t (logand first 7)))))
    (dotimes (i count code) (setq code (logior (ash code 6) (logand (funcall next-octet) 63))))))

;;; The code of the next character of STREAM, or -1 at its end.
(defun %stream-read-code (stream)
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
          (t (error "Not an input stream:" stream))))))
(defun %stream-unread-code (stream code)
  (%structure-set stream 8 (cons code (%structure-ref stream 8))))

(defun %end-of-file (stream eof-error-p eof-value)
  (if eof-error-p (error 'end-of-file :stream stream) eof-value))

(defun read-char (&optional stream (eof-error-p t) eof-value recursive-p)
  (let* ((stream (%check-open (%input-stream stream)))
         (code (%stream-read-code stream)))
    (if (< code 0) (%end-of-file stream eof-error-p eof-value) (code-char code))))
(defun read-char-no-hang (&optional stream (eof-error-p t) eof-value recursive-p)
  (read-char stream eof-error-p eof-value recursive-p))
(defun unread-char (character &optional stream)
  (%stream-unread-code (%input-stream stream) (char-code character))
  nil)
(defun peek-char (&optional peek-type stream (eof-error-p t) eof-value recursive-p)
  (let ((stream (%input-stream stream)))
    (loop (let ((code (%stream-read-code stream)))
            (cond ((< code 0) (return (%end-of-file stream eof-error-p eof-value)))
                  ((or (null peek-type)
                       (and (eq peek-type t) (not (%whitespace-code-p code)))
                       (and (characterp peek-type) (= code (char-code peek-type))))
                   (%stream-unread-code stream code)
                   (return (code-char code))))))))
(defun listen (&optional stream)
  (let ((stream (%input-stream stream)))
    (or (and (%structure-ref stream 8) t)
        (and (eq (%stream-kind stream) :string-input) (< (%structure-ref stream 6) (%structure-ref stream 7)))
        (and (eq (%stream-kind stream) :fd) (< (%structure-ref stream 6) (%structure-ref stream 7))))))
(defun clear-input (&optional stream) nil)

(defun read-line (&optional stream (eof-error-p t) eof-value recursive-p)
  "Reads a line from STREAM; returns it and whether the end of the file ended
it in place of a newline."
  (let ((stream (%check-open (%input-stream stream))) (codes nil))
    (loop (let ((code (%stream-read-code stream)))
            (cond ((< code 0)
                   (return (if codes
                               (values (map 'string #'code-char (nreverse codes)) t)
                               (values (%end-of-file stream eof-error-p eof-value) t))))
                  ((= code 10) (return (values (map 'string #'code-char (nreverse codes)) nil)))
                  (t (push code codes)))))))

(defun read-byte (stream &optional (eof-error-p t) eof-value)
  (let ((octet (%stream-read-octet (%check-open stream))))
    (if (< octet 0) (%end-of-file stream eof-error-p eof-value) octet)))
(defun read-sequence (sequence stream &key (start 0) end)
  (let ((end (or end (length sequence))) (i start))
    (loop (when (>= i end) (return i))
          (let ((element (if (equal (stream-element-type stream) '(unsigned-byte 8))
                             (read-byte stream nil nil)
                             (read-char stream nil nil))))
            (unless element (return i))
            (setf (elt sequence i) element)
            (setq i (+ i 1))))))

;;; Files

(defun %open-file-stream (path direction element-type if-exists if-does-not-exist)
  "A stream to the file PATH, or NIL, as OPEN describes."
  (let* ((status (%file-status path))
         (writing (member direction '(:output :io)))
         (access (case direction ((:input :probe) +open-read+) ((:output) +open-write+) (t (logior +open-read+ +open-write+))))
         (flags (cond ((null status)
                       (case if-does-not-exist
                         ((:error) (error 'file-error :pathname path))
                         ((nil) (return-from %open-file-stream nil))
                         (t +open-create+)))
                      ((not writing) 0)
                      (t (case if-exists
                           ((:error) (error 'file-error :pathname path))
                           ((nil) (return-from %open-file-stream nil))
                           ((:overwrite) 0)
                           ((:append) +open-append+)
                           (t +open-truncate+))))))
    (let ((stream (%make-stream :fd :descriptor (%open-file-descriptor path (logior access flags))
                                    :direction (if (eq direction :probe) :input direction)
                                    :pathname path :element-type element-type)))
      (when (eq direction :probe) (close stream))
      stream)))

(defun close (stream &key abort)
  (when (and (eq (%stream-kind (%check-stream stream)) :fd) (%structure-ref stream 10))
    (%close-file-descriptor (%structure-ref stream 1)))
  (let ((was-open (%structure-ref stream 10)))
    (%structure-set stream 10 nil)
    was-open))

(defun file-length (stream)
  "The length of the file of STREAM, a file stream, or NIL."
  (unless (and (streamp stream) (eq (%stream-kind stream) :fd))
    (error 'type-error :datum stream :expected-type 'file-stream))
  (let ((status (%file-status (namestring (%structure-ref stream 11)))))
    (and status (second status))))

(defun file-position (stream &optional position)
  (if (not (eq (%stream-kind stream) :fd))
      (if position
          (progn (%structure-set stream 6 position) t)
          (case (%stream-kind stream)
            ((:string-input) (%structure-ref stream 6))
            ;; The characters written so far (CLHS, FILE-POSITION).
            ((:string-output) (length (%structure-ref stream 4)))
            (t nil)))
      (if position
          (progn (%structure-set stream 6 0) (%structure-set stream 7 0) (%structure-set stream 8 nil)
                 (>= (%file-position-of (%structure-ref stream 1) position) 0))
          (- (%file-position-of (%structure-ref stream 1))
             (- (%structure-ref stream 7) (%structure-ref stream 6))))))

(defmacro with-open-stream ((variable stream) &body body)
  `(let ((,variable ,stream))
     ,@(%declarations-of body)
     (unwind-protect (progn ,@(body-forms body nil)) (when ,variable (close ,variable)))))
(defmacro with-input-from-string ((variable string &key (start 0) end index) &body body)
  `(let ((,variable (make-string-input-stream ,string ,start ,end)))
     ,@(%declarations-of body)
     (multiple-value-prog1 (progn ,@(body-forms body nil))
       ,@(when index `((setf ,index (file-position ,variable)))))))
(defmacro with-output-to-string ((variable &optional string &key (element-type ''character)) &body body)
  (let ((target (gensym "STRING")) (type (gensym "ELEMENT-TYPE")))
    (if string
        ;; The string and element type forms are evaluated outside the scope
        ;; of the declarations; the element type is not used with a string.
        `(let ((,target ,string) (,type ,element-type))
           (declare (ignore ,type))
           (let ((,variable (make-string-output-stream)))
             ,@(%declarations-of body)
             (multiple-value-prog1 (progn ,@(body-forms body nil))
               (dolist (c (coerce (get-output-stream-string ,variable) 'list)) (vector-push-extend c ,target)))))
        `(let ((,variable (make-string-output-stream :element-type ,element-type)))
           ,@(%declarations-of body)
           (progn ,@(body-forms body nil))
           (get-output-stream-string ,variable)))))

;;; Errors of the reader, as conditions (CLHS 2.2, 23.1.1): a READER-ERROR
;;; for syntax that is not well formed, and an END-OF-FILE for input that ends
;;; inside an object.

(define-condition %simple-reader-error (simple-condition reader-error) ())

(defun %reader-error (message &optional object)
  "Signals a READER-ERROR on the source of the reader: the syntax read is not
well formed."
  (error '%simple-reader-error :stream *reader-source*
         :format-control "~A~@[: ~S~]" :format-arguments (list message object)))

(defun %reader-end-of-file (message)
  "Signals an END-OF-FILE on the source of the reader: the input ended inside
an object."
  (declare (ignore message))
  (error 'end-of-file :stream *reader-source*))

;;; The reader reads from streams

(defun %stream-reader-next-code () (%stream-read-code *reader-source*))
(defun %stream-reader-unread-code (code)
  "Pushes CODE back onto the source of the reader. The end of file, a negative
code, is not pushed back: the source returns it again, and a code pushed back
counts as a character not yet read."
  (when (>= code 0) (%stream-unread-code *reader-source* code)))

(defun %stream-read (&optional stream (eof-error-p t) eof-value recursive-p)
  "Reads an object from STREAM. A call that is not recursive consumes the
whitespace that ends a token, as READ does."
  (let ((*reader-source* (%check-open (%input-stream stream)))
        (*%preserve-whitespace* (and recursive-p *%preserve-whitespace*)))
    (%read-from-source eof-error-p eof-value recursive-p)))

(defun read-preserving-whitespace (&optional stream (eof-error-p t) eof-value recursive-p)
  "Reads an object from STREAM, as READ, but leaves unread the whitespace that
ends a token (CLHS 23.1.3)."
  (let ((*reader-source* (%check-open (%input-stream stream)))
        (*%preserve-whitespace* (or (not recursive-p) *%preserve-whitespace*)))
    (%read-from-source eof-error-p eof-value recursive-p)))

(defun %stream-read-from-string (string &optional (eof-error-p t) eof-value &key (start 0) end
                                                                               preserve-whitespace)
  "Reads an object from STRING; returns it and the index of the first character
not read."
  (let ((stream (make-string-input-stream string start end)))
    (values (if preserve-whitespace
                (read-preserving-whitespace stream eof-error-p eof-value)
                (%stream-read stream eof-error-p eof-value))
            (- (%structure-ref stream 6) (length (%structure-ref stream 8))))))

(defun read-delimited-list (character &optional stream recursive-p)
  (let ((*reader-source* (%input-stream stream)) (items nil))
    (loop (let ((c (peek-char t stream)))
            (when (char= c character) (read-char stream) (return (nreverse items)))
            (push (%read-required) items)))))

;;; The standard streams, and the switch of the reader to streams: the
;;; characters it has put back move to the standard input.
(progn
  (setq *standard-output* (%make-stream :fd :descriptor 1 :direction :output))
  (setq *error-output* (%make-stream :fd :descriptor 2 :direction :output))
  (setq *terminal-io* (make-two-way-stream *standard-input* *standard-output*))
  (defvar *query-io* *terminal-io*)
  (defvar *debug-io* *terminal-io*)
  (setq *trace-output* *standard-output*)
  (%structure-set *standard-input* 8 *reader-pushback*)
  (setq *reader-pushback* nil)
  (setq *reader-source* *standard-input*)
  (fset '%reader-next-code #'%stream-reader-next-code)
  (fset '%reader-unread-code #'%stream-reader-unread-code)
  (fset 'read-from-string #'%stream-read-from-string)
  (fset 'read #'%stream-read))

(defun %reset-standard-input ()
  "Discards the input buffered when the image was saved."
  (%discard-input)
  (%structure-set *standard-input* 8 nil))
