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
;;;; redefined here to follow these streams to their components.

(defun make-broadcast-stream (&rest streams)
  "A stream whose output goes to each of STREAMS."
  (dolist (stream streams)
    (unless (and (streamp stream) (output-stream-p stream))
      (error 'type-error :datum stream :expected-type '(satisfies output-stream-p))))
  (%make-stream :broadcast :direction :output :output streams
                           :element-type (if streams (stream-element-type (car (last streams))) t)))
(defun broadcast-stream-streams (stream) (%structure-ref stream 14))

(defun make-concatenated-stream (&rest streams)
  "A stream that reads from each of STREAMS in turn."
  (dolist (stream streams)
    (unless (and (streamp stream) (input-stream-p stream))
      (error 'type-error :datum stream :expected-type '(satisfies input-stream-p))))
  (%make-stream :concatenated :direction :input :input streams
                              :element-type (if streams (stream-element-type (car streams)) t)))
(defun concatenated-stream-streams (stream) (%structure-ref stream 13))

(defun make-echo-stream (input-stream output-stream)
  "A stream that reads from INPUT-STREAM, writing what it reads to
OUTPUT-STREAM, and writes to OUTPUT-STREAM."
  (%make-stream :echo :direction :io :input input-stream :output output-stream))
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
          ((:string-input :fd) (< (%structure-ref stream 6) (%structure-ref stream 7)))
          ((:concatenated) (some #'listen (%structure-ref stream 13)))
          ((:echo) (listen (%structure-ref stream 13)))
          (t nil)))))

(defun fresh-line (&optional stream)
  "Writes a newline to STREAM unless it is at the start of a line; returns
whether it wrote one."
  (let ((target (%output-stream stream)))
    (if (= (%output-column target) 0) nil (progn (terpri stream) t))))
