;;;; 25-pretty.lisp
;;;; The pretty printer (CLHS 22.2): pretty printing streams, logical blocks,
;;;; conditional newlines, indentation and tabs, and pprint dispatch tables.
;;;;
;;;; Copyright (c) 2026 The EigenLisp Contributors. MIT License.
;;;;
;;;; The method is that of Waters' XP. Output to a pretty printing stream is
;;;; kept in a buffer, and the starts and ends of logical blocks, conditional
;;;; newlines and changes of indentation are kept in a queue, each at its
;;;; position in the output. Positions count every character sent to the
;;;; stream. An operation is decided, and the output before it sent on to the
;;;; destination, as soon as enough of the output that follows it is known:
;;;; when the end of the section it depends on is known, or when the output
;;;; already exceeds the line. A pretty printing stream is a stream of the kind
;;;; :PRETTY (12-streams.lisp), whose slot 13 holds its state and slot 14 its
;;;; destination.

(defvar *print-right-margin-default* 80
  "The line length used when *PRINT-RIGHT-MARGIN* is NIL.")

;;; The state of a pretty printing stream.
(defstruct (%pretty (:copier nil))
  "The state of a pretty printing stream."
  (target nil)
  (margin 80)
  (miser-width nil)
  (lines-limit nil)
  (buffer (make-string 128))
  (fill 0)
  (buffer-position 0)
  (offset 0)
  (queue nil)
  (queue-tail nil)
  (lines 0)
  (blocks nil)
  (layouts nil)
  (open-sections nil)
  (pending-prefix nil)
  (aborted nil))

;;; An operation in the queue. TYPE is :START, :END, :NEWLINE, :LITERAL or
;;; :INDENT. DEPTH is the depth in logical blocks of a newline, or of the block
;;; that contains a block that starts. END is the position of the end of the
;;; section after a newline, or of the section that contains a block, once it
;;; is known.
(defstruct (%pretty-op (:copier nil))
  "An operation in the queue of a pretty printing stream."
  type kind position depth end block amount)

;;; A logical block as the operations are queued.
(defstruct (%pretty-block (:copier nil))
  "A logical block of a pretty printing stream, as its output is queued."
  depth start-op prefix per-line-prefix suffix section-start)

;;; A logical block as its output is arranged.
(defstruct (%pretty-layout (:copier nil))
  "A logical block of a pretty printing stream, as its output is arranged."
  prefix-column start-column indentation per-line-prefix miser line)

(defun %pretty-stream-p (stream)
  "Whether STREAM is a pretty printing stream."
  (and (streamp stream) (eq (%stream-kind stream) :pretty)))

(defun %pretty-state (stream) (%structure-ref stream 13))

(defun %make-pretty-stream (target)
  "A pretty printing stream that sends its output to TARGET."
  (let ((state (make-%pretty :target target
                             :margin (or *print-right-margin* *print-right-margin-default*)
                             :miser-width *print-miser-width*
                             :lines-limit (%print-lines)
                             :offset (- (%output-column target)))))
    (%make-stream :pretty :direction :output :input state :output target)))

;;; Columns

(defun %pretty-end (state)
  "The position of the next character sent to the stream of STATE."
  (+ (%pretty-buffer-position state) (%pretty-fill state)))

(defun %pretty-column (state position)
  "The column of POSITION, if no line is broken before it that is not yet."
  (- position (%pretty-offset state)))

;;; The buffer

(defun %pretty-add-text (state text)
  "Adds TEXT, which has no newline, to the buffer of STATE."
  (let* ((buffer (%pretty-buffer state)) (fill (%pretty-fill state)) (needed (+ fill (length text))))
    (when (> needed (length buffer))
      (let ((larger (make-string (max needed (* 2 (length buffer))))))
        (replace larger buffer :end2 fill)
        (setf (%pretty-buffer state) larger)
        (setq buffer larger)))
    (replace buffer text :start1 fill)
    (setf (%pretty-fill state) needed)))

(defun %pretty-output (state end &optional trim)
  "Sends the buffered characters before the position END to the destination;
when TRIM is true, without the blanks just before END."
  (let* ((count (- end (%pretty-buffer-position state)))
         (buffer (%pretty-buffer state))
         (last count))
    (when trim
      (loop (when (or (= last 0) (char/= (char buffer (- last 1)) #\Space)) (return))
            (setq last (- last 1))))
    (when (> last 0)
      (%pretty-write-prefix state nil)
      (write-string buffer (%pretty-target state) :end last))
    (replace buffer buffer :start2 count :end2 (%pretty-fill state))
    (setf (%pretty-fill state) (- (%pretty-fill state) count))
    (setf (%pretty-buffer-position state) end)))

(defun %pretty-flush (state)
  "Sends on the characters that come before the first operation of the queue,
or all of them, but for the blanks at their end, which a line break would
remove."
  (let* ((head (car (%pretty-queue state)))
         (buffer (%pretty-buffer state))
         (last (- (if head (%pretty-op-position head) (%pretty-end state)) (%pretty-buffer-position state))))
    (loop (when (or (= last 0) (char/= (char buffer (- last 1)) #\Space)) (return))
          (setq last (- last 1)))
    (when (> last 0) (%pretty-output state (+ (%pretty-buffer-position state) last)))))

;;; The queue

(defun %pretty-enqueue (state op)
  (let ((cell (list op)))
    (if (%pretty-queue state)
        (setf (cdr (%pretty-queue-tail state)) cell)
        (setf (%pretty-queue state) cell))
    (setf (%pretty-queue-tail state) cell)
    op))

(defun %pretty-dequeue (state)
  (let ((op (pop (%pretty-queue state))))
    (when (null (%pretty-queue state)) (setf (%pretty-queue-tail state) nil))
    op))

;;; Line breaks

(defun %pretty-prefix (state indentation literal)
  "The text that starts a new line: the per-line prefixes of the open blocks,
each in its column, within blanks up to INDENTATION; for a LITERAL newline,
only up to the end of the last per-line prefix."
  (let ((end 0))
    (dolist (layout (%pretty-layouts state))
      (when (%pretty-layout-per-line-prefix layout)
        (setq end (max end (+ (%pretty-layout-prefix-column layout)
                              (length (%pretty-layout-per-line-prefix layout)))))))
    (let ((text (make-string (if literal end (max end indentation)) :initial-element #\Space)))
      (dolist (layout (reverse (%pretty-layouts state)) text)
        (let ((prefix (%pretty-layout-per-line-prefix layout)))
          (when prefix (replace text prefix :start1 (%pretty-layout-prefix-column layout))))))))

(defun %pretty-write-prefix (state trim)
  "Writes the text that starts the current line, if it is not yet written;
with TRIM, without its blanks at the end, for a line with nothing after them."
  (let ((prefix (%pretty-pending-prefix state)))
    (when prefix
      (setf (%pretty-pending-prefix state) nil)
      (write-string (if trim (string-right-trim " " prefix) prefix) (%pretty-target state)))))

(defun %pretty-abort (state position)
  "Ends the output at POSITION, as *PRINT-LINES* requires: \" ..\" and the
suffixes of the open blocks."
  (%pretty-output state position t)
  (%pretty-write-prefix state nil)
  (let ((target (%pretty-target state)))
    (write-string " .." target)
    (dolist (block (%pretty-blocks state))
      (write-string (%pretty-block-suffix block) target)))
  (setf (%pretty-aborted state) t)
  (throw state nil))

(defun %pretty-break (state position literal)
  "Breaks the line at POSITION: for a conditional newline, without the blanks
before it and with the indentation of the innermost block."
  (when (and (%pretty-lines-limit state) (>= (+ (%pretty-lines state) 1) (%pretty-lines-limit state)))
    (%pretty-abort state position))
  (%pretty-output state position (not literal))
  (let* ((layout (car (%pretty-layouts state)))
         (indentation (cond (literal 0)
                            ((null layout) 0)
                            ((%pretty-layout-miser layout) (%pretty-layout-start-column layout))
                            (t (%pretty-layout-indentation layout))))
         (prefix (%pretty-prefix state indentation literal)))
    ;; The prefix of a line is written with its first character, so that an
    ;; empty line ends without blanks.
    (%pretty-write-prefix state t)
    (write-char #\Newline (%pretty-target state))
    (setf (%pretty-pending-prefix state) prefix)
    (setf (%pretty-lines state) (+ (%pretty-lines state) 1))
    (setf (%pretty-offset state) (- position (length prefix)))))

;;; Decisions. A test of fitting returns T, NIL or :WAIT, when what follows
;;; is not yet known.

(defun %pretty-forced-p (state op end)
  "Whether a mandatory or literal newline lies after OP and before END."
  (dolist (other (cdr (member op (%pretty-queue state))) nil)
    (when (and end (>= (%pretty-op-position other) end)) (return nil))
    (when (or (eq (%pretty-op-type other) :literal)
              (and (eq (%pretty-op-type other) :newline) (eq (%pretty-op-kind other) :mandatory)))
      (return t))))

(defun %pretty-fits (state op end start-line final)
  "Whether the output from OP to END fits on the current line, with no line
broken since the line START-LINE."
  (cond ((/= (%pretty-lines state) start-line) nil)
        ((%pretty-forced-p state op end) nil)
        (end (<= (%pretty-column state end) (%pretty-margin state)))
        (final (<= (%pretty-column state (%pretty-end state)) (%pretty-margin state)))
        ((> (%pretty-column state (%pretty-end state)) (%pretty-margin state)) nil)
        (t :wait)))

(defun %pretty-break-p (state op final)
  "T, NIL or :WAIT: whether the conditional newline OP breaks the line."
  (let* ((layouts (%pretty-layouts state))
         (layout (car layouts))
         (miser (and layout (%pretty-layout-miser layout)))
         (containing-line (if (cdr layouts) (%pretty-layout-line (cadr layouts)) 0))
         (containing-end (%pretty-op-end (%pretty-block-start-op (%pretty-op-block op)))))
    (flet ((not-fitting (fits) (if (eq fits :wait) :wait (not fits))))
      (case (%pretty-op-kind op)
        ((:mandatory) t)
        ((:linear) (not-fitting (%pretty-fits state op containing-end containing-line final)))
        ((:miser) (if miser (not-fitting (%pretty-fits state op containing-end containing-line final)) nil))
        (t
         (cond ((> (%pretty-lines state) (%pretty-layout-line layout)) t)
               (miser (not-fitting (%pretty-fits state op containing-end containing-line final)))
               (t (not-fitting (%pretty-fits state op (%pretty-op-end op) (%pretty-lines state) final)))))))))

(defun %pretty-process (state final)
  "Decides the operations at the head of the queue that can be decided, and
sends on the output before the first that cannot. With FINAL, all the output
is known."
  (loop
    (let ((op (car (%pretty-queue state))))
      (when (null op) (return))
      (case (%pretty-op-type op)
        ((:start)
         (let* ((block (%pretty-op-block op))
                (prefix (or (%pretty-block-per-line-prefix block) (%pretty-block-prefix block)))
                (prefix-column (%pretty-column state (%pretty-op-position op)))
                (start-column (+ prefix-column (length prefix))))
           (push (make-%pretty-layout :prefix-column prefix-column :start-column start-column
                                      :indentation start-column
                                      :per-line-prefix (%pretty-block-per-line-prefix block)
                                      :miser (and (%pretty-miser-width state)
                                                  (<= (- (%pretty-margin state) start-column)
                                                      (%pretty-miser-width state)))
                                      :line (%pretty-lines state))
                 (%pretty-layouts state))))
        ((:end) (pop (%pretty-layouts state)))
        ((:indent)
         (let ((layout (car (%pretty-layouts state))))
           (unless (%pretty-layout-miser layout)
             (setf (%pretty-layout-indentation layout)
                   (max 0 (+ (if (eq (%pretty-op-kind op) :block)
                                 (%pretty-layout-start-column layout)
                                 (%pretty-column state (%pretty-op-position op)))
                             (%pretty-op-amount op)))))))
        ((:literal) (%pretty-break state (%pretty-op-position op) t))
        ((:newline)
         (let ((decision (%pretty-break-p state op final)))
           (when (eq decision :wait) (return))
           (when decision (%pretty-break state (%pretty-op-position op) nil))
           (setf (%pretty-layout-line (car (%pretty-layouts state))) (%pretty-lines state)))))
      (%pretty-dequeue state)))
  (%pretty-flush state))

;;; Output to a pretty printing stream

(defun %pretty-write (stream text)
  "Sends TEXT to the pretty printing stream STREAM."
  (let ((state (%pretty-state stream)))
    (unless (%pretty-aborted state)
      (let ((start 0))
        (loop (let ((newline (position #\Newline text :start start)))
                (%pretty-add-text state (subseq text start (or newline (length text))))
                (when (null newline) (return))
                (%pretty-enqueue state (make-%pretty-op :type :literal :position (%pretty-end state)))
                (setq start (+ newline 1)))))
      (%pretty-process state nil))))

(defun %pretty-newline (state kind)
  "Queues a conditional newline of KIND, which ends the sections that it ends."
  (let* ((block (car (%pretty-blocks state)))
         (depth (%pretty-block-depth block))
         (position (%pretty-end state)))
    ;; The sections that this newline ends, whether or not their operations
    ;; are still in the queue.
    (setf (%pretty-open-sections state)
          (remove-if (lambda (op)
                       (when (>= (%pretty-op-depth op) depth) (setf (%pretty-op-end op) position) t))
                     (%pretty-open-sections state)))
    (setf (%pretty-block-section-start block) position)
    (push (%pretty-enqueue state (make-%pretty-op :type :newline :kind kind :position position :depth depth
                                                  :block block))
          (%pretty-open-sections state))
    (%pretty-process state nil)))

(defun %pretty-start-block (state prefix per-line-prefix suffix)
  (let* ((depth (length (%pretty-blocks state)))
         (op (make-%pretty-op :type :start :position (%pretty-end state) :depth depth))
         (block (make-%pretty-block :depth (+ depth 1) :start-op op :prefix prefix
                                    :per-line-prefix per-line-prefix :suffix (or suffix ""))))
    (setf (%pretty-op-block op) block)
    (%pretty-enqueue state op)
    (push op (%pretty-open-sections state))
    (push block (%pretty-blocks state))
    (%pretty-add-text state (or per-line-prefix prefix ""))
    (setf (%pretty-block-section-start block) (%pretty-end state))
    (%pretty-process state nil)))

(defun %pretty-end-block (state)
  (let ((block (car (%pretty-blocks state))))
    (%pretty-add-text state (%pretty-block-suffix block))
    (pop (%pretty-blocks state))
    (%pretty-enqueue state (make-%pretty-op :type :end :position (%pretty-end state)))
    (%pretty-process state nil)))

(defun %pretty-finish (state)
  "Ends the output of STATE: every section not yet ended ends here."
  (unless (%pretty-aborted state)
    (dolist (op (%pretty-open-sections state))
      (setf (%pretty-op-end op) (%pretty-end state)))
    (setf (%pretty-open-sections state) nil)
    (%pretty-process state t)
    (%pretty-output state (%pretty-end state))))

(defun %pretty-current-column (stream)
  (let ((state (%pretty-state stream)))
    (%pretty-column state (%pretty-end state))))

;;; The interface (CLHS 22.4)

(defun %pretty-target-stream (designator)
  "The pretty printing stream that DESIGNATOR denotes, when *PRINT-PRETTY* is
true, or NIL."
  (let ((stream (%output-stream designator)))
    (and *print-pretty* (%pretty-stream-p stream) stream)))

(defun pprint-newline (kind &optional stream)
  "Queues a conditional newline of KIND on STREAM, a pretty printing stream."
  (unless (member kind '(:linear :fill :miser :mandatory))
    (error 'type-error :datum kind :expected-type '(member :linear :fill :miser :mandatory)))
  (let ((stream (%pretty-target-stream stream)))
    (when (and stream (not (%pretty-aborted (%pretty-state stream))))
      (%pretty-newline (%pretty-state stream) kind)))
  nil)

(defun pprint-indent (relative-to n &optional stream)
  "Sets the indentation of the innermost logical block of STREAM, to take
effect after the next line break."
  (unless (member relative-to '(:block :current))
    (error 'type-error :datum relative-to :expected-type '(member :block :current)))
  (unless (realp n) (error 'type-error :datum n :expected-type 'real))
  (let ((stream (%pretty-target-stream stream)))
    (when (and stream (not (%pretty-aborted (%pretty-state stream))))
      (let ((state (%pretty-state stream)))
        (%pretty-enqueue state (make-%pretty-op :type :indent :kind relative-to
                                                :position (%pretty-end state) :amount (round n))))))
  nil)

(defun %tab-spaces (kind column colnum colinc)
  "The number of blanks that the tab of KIND moves from COLUMN, as ~T does."
  (case kind
    ((:line :section)
     (cond ((< column colnum) (- colnum column))
           ((= colinc 0) 0)
           (t (- colinc (mod (- column colnum) colinc)))))
    (t (+ colnum (if (> colinc 0) (mod (- (+ column colnum)) colinc) 0)))))

(defun pprint-tab (kind colnum colinc &optional stream)
  "Moves to a column of STREAM, as the ~T directive does."
  (unless (member kind '(:line :section :line-relative :section-relative))
    (error 'type-error :datum kind :expected-type '(member :line :section :line-relative :section-relative)))
  (let ((stream (%pretty-target-stream stream)))
    (when (and stream (not (%pretty-aborted (%pretty-state stream))))
      (let* ((state (%pretty-state stream))
             (column (%pretty-column state (%pretty-end state)))
             (origin (if (member kind '(:section :section-relative))
                         (%pretty-column state (%pretty-block-section-start (car (%pretty-blocks state))))
                         0))
             (spaces (%tab-spaces kind (- column origin) colnum colinc)))
        (%pretty-add-text state (make-string spaces :initial-element #\Space))
        (%pretty-process state nil))))
  nil)

;;; Circularity and sharing (CLHS 22.1.3, *PRINT-CIRCLE*). An object is
;;; printed twice: a first pass, to a stream that discards its output, finds
;;; the objects reached more than once; the second prints #n= before the first
;;; of each and #n# for the others. *%CIRCLE-TABLE* maps each object reached to
;;; :SEEN, to :SHARED, or to its label once printed.

(defvar *%circle-scanning* nil "Whether the first pass of circularity is running.")
(defvar *%circle-counter* 0 "The last label of the second pass.")
(defvar *%circle-current* nil
  "The object whose reference %OUTPUT-OBJECT has just checked, so that its
logical block does not check it again.")

(defun %circle-candidate-p (object)
  "Whether OBJECT can be shared in printed output."
  (or (consp object)
      (and (arrayp object) (not (stringp object)))
      (and (symbolp object) object (null (symbol-package object)))
      (%structure-p object)))

(defun %circle-reference (object stream)
  "Checks a reference to OBJECT: prints #n# and returns true for one already
labelled; prints #n= for the first of a shared object; returns NIL when OBJECT
is to be printed."
  (let ((entry (gethash object *%circle-table*)))
    (cond (*%circle-scanning*
           (if entry
               (progn (setf (gethash object *%circle-table*) :shared) t)
               (progn (setf (gethash object *%circle-table*) :seen) (setq *%circle-current* object) nil)))
          ((integerp entry)
           (write-char #\# stream) (%write-integer entry 10 stream) (write-char #\# stream) t)
          ((eq entry :shared)
           (setq *%circle-counter* (+ *%circle-counter* 1))
           (setf (gethash object *%circle-table*) *%circle-counter*)
           (write-char #\# stream) (%write-integer *%circle-counter* 10 stream) (write-char #\= stream)
           (setq *%circle-current* object)
           nil)
          (t (setq *%circle-current* object) nil))))

(defun %circle-block-reference (object stream)
  "%CIRCLE-REFERENCE for the object of a logical block, which its printing may
have checked already."
  (cond ((null *%circle-table*) nil)
        ((eq object *%circle-current*) (setq *%circle-current* nil) nil)
        (t (%circle-reference object stream))))

(defun %circle-shared-p (tail)
  "Whether the tail TAIL of a list being printed is reached more than once, so
that it is printed as \". \" and the tail."
  (let ((entry (gethash tail *%circle-table*)))
    (if *%circle-scanning*
        (if entry
            (progn (setf (gethash tail *%circle-table*) :shared) t)
            (progn (setf (gethash tail *%circle-table*) :seen) nil))
        (or (eq entry :shared) (integerp entry)))))

(defun %output-with-circle (object stream level)
  "Prints OBJECT under *PRINT-CIRCLE*, in two passes."
  (let ((*%circle-table* (make-hash-table :test 'eq)) (*%circle-counter* 0) (*%circle-current* nil))
    (let ((*%circle-scanning* t)) (%output-object object (make-broadcast-stream) level))
    (setq *%circle-current* nil)
    (let ((*%circle-scanning* nil)) (%output-object object stream level))))

;;; Logical blocks

(defun %pprint-logical-block (designator object prefix per-line-prefix suffix function)
  "Prints OBJECT in a logical block on DESIGNATOR, by FUNCTION of the pretty
printing stream and OBJECT."
  (when (and prefix per-line-prefix) (error "Both :PREFIX and :PER-LINE-PREFIX are given."))
  (dolist (string (list prefix per-line-prefix suffix))
    (unless (or (null string) (stringp string)) (error 'type-error :datum string :expected-type 'string)))
  ;; The object that this block makes current is current only within it, so
  ;; that a later block for the same object finds it shared.
  (let ((stream (%output-stream designator)) (*%circle-current* *%circle-current*))
    (cond ((not (listp object)) (write object :stream stream))
          ((and *print-circle* (null *%circle-table*) object)
           ;; Not within a printing function that checks circularity: the two
           ;; passes run here.
           (let ((*%circle-table* (make-hash-table :test 'eq)) (*%circle-counter* 0) (*%circle-current* nil))
             (let ((*%circle-scanning* t))
               (%pprint-logical-block (make-broadcast-stream) object prefix per-line-prefix suffix function))
             (setq *%circle-current* nil)
             (let ((*%circle-scanning* nil))
               (%pprint-logical-block stream object prefix per-line-prefix suffix function))))
          ((and object (%circle-block-reference object stream)))
          ((and (%print-level) (>= *%print-depth* (%print-level))) (write-char #\# stream))
          ((%pretty-stream-p stream)
           (let ((state (%pretty-state stream)) (*%print-depth* (+ *%print-depth* 1)))
             (unless (%pretty-aborted state)
               (%pretty-start-block state prefix per-line-prefix suffix)
               (funcall function stream object)
               (unless (%pretty-aborted state) (%pretty-end-block state)))))
          (t
           (let* ((pretty (%make-pretty-stream stream))
                  (state (%pretty-state pretty))
                  (*%print-depth* (+ *%print-depth* 1)))
             (catch state
               (%pretty-start-block state prefix per-line-prefix suffix)
               (funcall function pretty object)
               (%pretty-end-block state)
               (%pretty-finish state))))))
  nil)

(defun %pprint-pop-exit-p (list count stream checked)
  "Whether pprint-pop of LIST, after COUNT pops, ends the logical block, having
printed what ends it on STREAM. CHECKED is NIL when the block has no list."
  (cond ((not checked) (and (%print-length) (>= count (%print-length))
                            (progn (write-string "..." stream) t)))
        ((not (listp list)) (write-string ". " stream) (write list :stream stream) t)
        ((and (%print-length) (>= count (%print-length))) (write-string "..." stream) t)
        ((and (> count 0) list *%circle-table* (%circle-shared-p list))
         (write-string ". " stream) (write list :stream stream) t)
        (t nil)))

(defun %block-string (string)
  "STRING, given to pprint-logical-block as a prefix or suffix, which must be
a string (CLHS PPRINT-LOGICAL-BLOCK)."
  (unless (stringp string) (error 'type-error :datum string :expected-type 'string))
  string)

(defmacro pprint-logical-block ((stream-symbol object &key (prefix nil prefix-p) (per-line-prefix nil per-line-p)
                                                    (suffix nil suffix-p))
                                &body body)
  "Prints the output of BODY in a logical block on the stream that
STREAM-SYMBOL denotes, bound in BODY to a pretty printing stream."
  (if (and prefix-p per-line-p)
      '(error "Both :PREFIX and :PER-LINE-PREFIX are given to pprint-logical-block.")
      (%pprint-logical-block-expansion stream-symbol object prefix prefix-p per-line-prefix per-line-p
                                       suffix suffix-p body)))

(defun %pprint-logical-block-expansion (stream-symbol object prefix prefix-p per-line-prefix per-line-p
                                        suffix suffix-p body)
  "The expansion of pprint-logical-block."
  (let* ((variable (cond ((null stream-symbol) '*standard-output*)
                         ((eq stream-symbol t) '*terminal-io*)
                         (t stream-symbol)))
         (list (gensym "LIST")) (count (gensym "COUNT")) (exit (gensym "EXIT"))
         (checked (gensym "CHECKED")) (object-value (gensym "OBJECT")) (parsed (%parse-body body nil)))
    `(let ((,object-value ,object))
       (%pprint-logical-block ,variable ,object-value
                              ,(and prefix-p (list '%block-string prefix))
                              ,(and per-line-p (list '%block-string per-line-prefix))
                              ,(and suffix-p (list '%block-string suffix))
                              (lambda (,variable ,list)
                                (let ((,count 0) (,checked (and ,list t)))
                                  (declare (ignorable ,count ,checked))
                                  (block ,exit
                                    (macrolet ((pprint-pop ()
                                                 '(if (%pprint-pop-exit-p ,list ,count ,variable ,checked)
                                                      (return-from ,exit nil)
                                                      (progn (setq ,count (+ ,count 1))
                                                             (if (consp ,list) (pop ,list) nil))))
                                               (pprint-exit-if-list-exhausted ()
                                                 '(when (null ,list) (return-from ,exit nil))))
                                      ,@(first parsed)
                                      ,@(third parsed)))))))))

;;; The standard functions of printing lists

(defun %pprint-list (stream object colon-p kind tabsize)
  (pprint-logical-block (stream object :prefix (if colon-p "(" "") :suffix (if colon-p ")" ""))
    (pprint-exit-if-list-exhausted)
    (loop (write (pprint-pop) :stream stream)
          (pprint-exit-if-list-exhausted)
          (write-char #\Space stream)
          (when tabsize (pprint-tab :section-relative 0 tabsize stream))
          (pprint-newline kind stream))))

(defun pprint-fill (stream object &optional (colon-p t) at-sign-p)
  "Prints the list OBJECT with as many elements on each line as fit."
  (declare (ignore at-sign-p))
  (%pprint-list stream object colon-p :fill nil)
  nil)

(defun pprint-linear (stream object &optional (colon-p t) at-sign-p)
  "Prints the list OBJECT on one line, or with each element on a line."
  (declare (ignore at-sign-p))
  (%pprint-list stream object colon-p :linear nil)
  nil)

(defun pprint-tabular (stream object &optional (colon-p t) at-sign-p (tabsize 16))
  "Prints the list OBJECT as pprint-fill does, with its elements in columns
TABSIZE apart."
  (declare (ignore at-sign-p))
  (%pprint-list stream object colon-p :fill (or tabsize 16))
  nil)

;;; Pprint dispatch tables (CLHS 22.2.1.4). An entry is a list of its type
;;; specifier, its function and its priority; among entries of the same
;;; priority, the entry installed last is chosen.

(defstruct (pprint-dispatch-table (:constructor %make-pprint-dispatch-table) (:copier nil)
                                  (:predicate %pprint-dispatch-table-p))
  "A pprint dispatch table."
  (entries nil))

(defvar *%initial-pprint-dispatch* nil "The initial pprint dispatch table.")

(defun %check-pprint-dispatch-table (table)
  (cond ((null table) *%initial-pprint-dispatch*)
        ((%pprint-dispatch-table-p table) table)
        (t (error 'type-error :datum table :expected-type '(or pprint-dispatch-table null)))))

(defun copy-pprint-dispatch (&optional (table *print-pprint-dispatch*))
  "A copy of TABLE, or of the initial pprint dispatch table when TABLE is NIL."
  (%make-pprint-dispatch-table
   :entries (copy-list (pprint-dispatch-table-entries (%check-pprint-dispatch-table table)))))

(defun set-pprint-dispatch (type-specifier function &optional (priority 0) (table *print-pprint-dispatch*))
  "Installs FUNCTION, of priority PRIORITY, for objects of TYPE-SPECIFIER in
TABLE, or removes the entry of TYPE-SPECIFIER when FUNCTION is NIL."
  (unless (realp priority) (error 'type-error :datum priority :expected-type 'real))
  (unless (%pprint-dispatch-table-p table)
    (error 'type-error :datum table :expected-type 'pprint-dispatch-table))
  (let ((entries (remove type-specifier (pprint-dispatch-table-entries table) :key #'first :test #'equal)))
    (setf (pprint-dispatch-table-entries table)
          (if function (cons (list type-specifier function priority) entries) entries)))
  nil)

(defvar *%pprint-skip* nil "The object that the pprint dispatch table is not to print.")

(defun %print-normally (stream object)
  "Prints OBJECT to STREAM as if the pprint dispatch table had no entry for it."
  (let ((*%pprint-skip* object)) (write object :stream stream)))

(defun pprint-dispatch (object &optional (table *print-pprint-dispatch*))
  "The function of the entry of TABLE of the highest priority whose type
OBJECT is of, and whether there is one."
  (let ((best nil))
    (dolist (entry (pprint-dispatch-table-entries (%check-pprint-dispatch-table table)))
      (when (and (or (null best) (> (third entry) (third best))) (typep object (first entry)))
        (setq best entry)))
    (if best (values (second best) t) (values #'%print-normally nil))))

;;; The initial table: quoted forms in their short forms, other lists and
;;; vectors as pprint-fill prints them.

(defun %pprint-quote (stream list)
  (if (and (consp (cdr list)) (null (cddr list)))
      (progn (write-string (if (eq (car list) 'quote) "'" "#'") stream)
             (write (cadr list) :stream stream))
      (pprint-fill stream list)))

(defun %pprint-vector (stream vector)
  (pprint-logical-block (stream nil :prefix "#(" :suffix ")")
    (let ((end (length vector)) (i 0))
      (when (> end 0)
        (loop (pprint-pop)
              (write (aref vector i) :stream stream)
              (setq i (+ i 1))
              (when (= i end) (return))
              (write-char #\Space stream)
              (pprint-newline :fill stream))))))

(setq *%initial-pprint-dispatch* (%make-pprint-dispatch-table))
(set-pprint-dispatch 'cons #'pprint-fill -10 *%initial-pprint-dispatch*)
(set-pprint-dispatch '(cons (member quote function)) #'%pprint-quote -5 *%initial-pprint-dispatch*)
(set-pprint-dispatch '(and vector (not string) (not bit-vector)) #'%pprint-vector -10 *%initial-pprint-dispatch*)
(setq *print-pprint-dispatch* (copy-pprint-dispatch nil))

(defun %pretty-print-hook (object stream level)
  "Prints OBJECT, at the depth LEVEL, by the pprint dispatch table when
*PRINT-PRETTY* is true and the table has an entry for it; returns whether it
did."
  (and *print-pretty*
       (not (eq object *%pprint-skip*))
       (multiple-value-bind (function found) (pprint-dispatch object)
         (and found (let ((*%print-depth* level) (*%pprint-skip* nil)) (funcall function stream object) t)))))

(setq *%pretty-hook* #'%pretty-print-hook)

(defun %output-column (stream)
  "The column of the next character written to STREAM."
  (if (%pretty-stream-p stream)
      (%pretty-current-column stream)
      (let ((column (%structure-ref stream 3))) (if (integerp column) column 0))))

(defun pprint (object &optional stream)
  "Prints a newline and OBJECT to STREAM, pretty and with escapes."
  (let ((stream (%output-stream stream)))
    (terpri stream)
    (write object :stream stream :escape t :pretty t)
    (values)))
