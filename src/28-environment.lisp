;;;; 28-environment.lisp
;;;; The remaining operators of hash tables (CLHS 18), time (CLHS 25.1.4),
;;;; symbols and functions, streams, and the environment (CLHS 25): apropos,
;;;; describe, trace, disassemble, modules, and the queries of the machine.
;;;;
;;;; Copyright (c) 2026 The EigenLisp Contributors. MIT License.

;;; Hash tables. A table grows, by doubling its buckets, when its count
;;; exceeds twice the number of its buckets.

(defun make-hash-table (&key (test 'eql) (size 64) (rehash-size 2.0) (rehash-threshold 1))
  "A hash table of TEST, one of EQ, EQL, EQUAL and EQUALP, as a symbol or a
function, with room for about SIZE entries. REHASH-SIZE and REHASH-THRESHOLD
are checked and otherwise ignored: a table doubles when it is full."
  (unless (and (integerp size) (>= size 0)) (error 'type-error :datum size :expected-type '(integer 0 *)))
  (unless (or (and (integerp rehash-size) (>= rehash-size 1)) (and (floatp rehash-size) (> rehash-size 1)))
    (error 'type-error :datum rehash-size :expected-type '(or (integer 1 *) (float (1.0) *))))
  (unless (and (realp rehash-threshold) (<= 0 rehash-threshold 1))
    (error 'type-error :datum rehash-threshold :expected-type '(real 0 1)))
  (let ((table (%make-structure 'hash-table 3))
        (test (cond ((member test '(eq eql equal equalp)) test)
                    ((eq test #'eq) 'eq)
                    ((eq test #'eql) 'eql)
                    ((eq test #'equal) 'equal)
                    ((eq test #'equalp) 'equalp)
                    (t (error 'type-error :datum test :expected-type '(member eq eql equal equalp))))))
    (%structure-set table 0 test)
    (%structure-set table 1 0)
    (%structure-set table 2 (make-array (max (ceiling size 2) 8) :initial-element nil))
    table))

(defun hash-table-size (table)
  "The number of entries TABLE holds before it grows."
  (* 2 (length (%structure-ref (%check-hash-table table) 2))))
(defun hash-table-rehash-size (table) (%check-hash-table table) 2.0)
(defun hash-table-rehash-threshold (table) (%check-hash-table table) 1.0)

(defmacro with-hash-table-iterator ((name hash-table) &body body)
  "Evaluates BODY with NAME a local macro that returns, each time, true and
the key and value of an entry of HASH-TABLE, then NIL when there are no more."
  (let ((entries (gensym "ENTRIES")))
    `(let ((,entries (%hash-table-entries ,hash-table)))
       (macrolet ((,name () '(if ,entries
                                 (let ((entry (pop ,entries))) (values t (car entry) (cdr entry)))
                                 nil)))
         ,@body))))

(defun %hash-table-entries (table)
  "The entries of TABLE, as a list of conses of a key and a value."
  (let ((entries nil))
    (maphash (lambda (key value) (push (cons key value) entries)) table)
    entries))

;;; Time. A universal time counts seconds from 1900-01-01 00:00 GMT (CLHS
;;; 25.1.4.2). The VLM gives no time zone of the host, so the local time zone
;;; of Core is GMT, time zone 0, without daylight saving time.

(defun %days-to-civil (days)
  "The year, month and day of the date DAYS days after 1970-01-01, by the
proleptic Gregorian calendar."
  (let* ((z (+ days 719468))
         (era (floor z 146097))
         (day-of-era (- z (* era 146097)))
         (year-of-era (floor (- day-of-era (floor day-of-era 1460) (- (floor day-of-era 36524))
                                (floor day-of-era 146096))
                             365))
         (year (+ year-of-era (* era 400)))
         (day-of-year (- day-of-era (- (+ (* 365 year-of-era) (floor year-of-era 4)) (floor year-of-era 100))))
         (month-index (floor (+ (* 5 day-of-year) 2) 153))
         (day (+ (- day-of-year (floor (+ (* 153 month-index) 2) 5)) 1))
         (month (if (< month-index 10) (+ month-index 3) (- month-index 9))))
    (values (if (<= month 2) (+ year 1) year) month day)))

(defun %civil-to-days (year month day)
  "The number of days from 1970-01-01 to the date YEAR, MONTH, DAY."
  (let* ((year (if (<= month 2) (- year 1) year))
         (era (floor year 400))
         (year-of-era (- year (* era 400)))
         (day-of-year (+ (floor (+ (* 153 (if (> month 2) (- month 3) (+ month 9))) 2) 5) (- day 1)))
         (day-of-era (+ (* year-of-era 365) (floor year-of-era 4) (- (floor year-of-era 100)) day-of-year)))
    (+ (* era 146097) day-of-era -719468)))

(defconstant +days-1900-to-1970+ 25567)

(defun %check-time-zone (time-zone)
  (unless (and (rationalp time-zone) (<= -24 time-zone 24) (integerp (* time-zone 3600)))
    (error 'type-error :datum time-zone :expected-type '(rational -24 24)))
  time-zone)

(defun decode-universal-time (universal-time &optional time-zone)
  "The second, minute, hour, date, month, year, day of the week (0 for Monday),
whether daylight saving time is in effect, and the time zone of
UNIVERSAL-TIME, in TIME-ZONE or the local time zone."
  (unless (and (integerp universal-time) (>= universal-time 0))
    (error 'type-error :datum universal-time :expected-type '(integer 0 *)))
  (let* ((zone (if time-zone (%check-time-zone time-zone) 0))
         (seconds (- universal-time (* zone 3600))))
    (multiple-value-bind (days second-of-day) (floor seconds 86400)
      (multiple-value-bind (year month date) (%days-to-civil (- days +days-1900-to-1970+))
        (values (mod second-of-day 60) (mod (floor second-of-day 60) 60) (floor second-of-day 3600)
                date month year (mod days 7) nil zone)))))

(defun encode-universal-time (second minute hour date month year &optional time-zone)
  "The universal time of the moment given, in TIME-ZONE or the local time
zone. A YEAR below 100 is the year within fifty years of the current year
that ends with those digits."
  (let* ((zone (if time-zone (%check-time-zone time-zone) 0))
         (year (if (< year 100)
                   (let* ((current (nth-value 5 (decode-universal-time (get-universal-time))))
                          (candidate (+ year (* 100 (floor current 100)))))
                     (cond ((> (- candidate current) 50) (- candidate 100))
                           ((> (- current candidate) 50) (+ candidate 100))
                           (t candidate)))
                   year)))
    (+ (* (+ (%civil-to-days year month date) +days-1900-to-1970+) 86400)
       (* hour 3600) (* minute 60) second (* zone 3600))))

(defun get-decoded-time ()
  "The decoded form of the current universal time, as DECODE-UNIVERSAL-TIME."
  (decode-universal-time (get-universal-time)))

;;; Symbols and functions

(defvar *gentemp-counter* 0 "The number that GENTEMP tries next.")

(defun gentemp (&optional (prefix "T") (package *package*))
  "A new symbol interned in PACKAGE, named PREFIX and a number, that was not
accessible there before."
  (unless (stringp prefix) (error 'type-error :datum prefix :expected-type 'string))
  (loop (setq *gentemp-counter* (+ *gentemp-counter* 1))
        (let ((name (concatenate 'string prefix (princ-to-string *gentemp-counter*))))
          (unless (nth-value 1 (find-symbol name package))
            (return (values (intern name package)))))))

(defun copy-symbol (symbol &optional copy-properties)
  "A new uninterned symbol of the name of SYMBOL; when COPY-PROPERTIES is true,
with its value, function and a copy of its property list."
  (let ((copy (make-symbol (symbol-name symbol))))
    (when copy-properties
      (when (boundp symbol) (setf (symbol-value copy) (symbol-value symbol)))
      (when (fboundp symbol) (setf (symbol-function copy) (symbol-function symbol)))
      (setf (symbol-plist copy) (copy-list (symbol-plist symbol))))
    copy))

(defun (setf fdefinition) (function name)
  "Makes FUNCTION the global function definition of NAME."
  (unless (functionp function) (error 'type-error :datum function :expected-type 'function))
  (%set-fdefinition (%check-function-name name) function)
  function)

(defun compiled-function-p (object)
  "Whether OBJECT is a compiled function: every function of Core is compiled."
  (functionp object))

(deftype compiled-function () '(satisfies compiled-function-p))

(defun function-lambda-expression (function)
  "NIL, true and NIL: Core does not keep the lambda expressions or names of
functions, which the standard permits."
  (unless (functionp function) (error 'type-error :datum function :expected-type 'function))
  (values nil t nil))

;;; Streams. The external format of every file stream is UTF-8.

(defun stream-external-format (stream)
  "The external format of the file stream STREAM, :UTF-8."
  (unless (streamp stream) (error 'type-error :datum stream :expected-type 'stream))
  :utf-8)

(defun file-string-length (stream object)
  "The number of octets that writing the character or string OBJECT to the
file stream STREAM would write."
  (unless (and (streamp stream) (eq (%stream-kind stream) :fd))
    (error 'type-error :datum stream :expected-type 'file-stream))
  (length (%string-octets (if (characterp object) (string object) object) nil)))

;;; Apropos

(defun %apropos-symbols (string package)
  "The symbols of PACKAGE, or of all packages, whose names contain STRING,
compared without case."
  (let ((string (string string)) (found nil))
    (flet ((note (symbol)
             (when (search string (symbol-name symbol) :test #'char-equal) (pushnew symbol found))))
      (if package
          (do-symbols (symbol package) (note symbol))
          (do-all-symbols (symbol) (note symbol))))
    found))

(defun apropos-list (string &optional package)
  "The symbols whose names contain STRING, in PACKAGE or in all packages."
  (%apropos-symbols string package))

(defun apropos (string &optional package)
  "Prints the symbols whose names contain STRING, in PACKAGE or in all
packages, with what they name."
  (dolist (symbol (sort (%apropos-symbols string package) #'string< :key #'symbol-name))
    (fresh-line)
    (prin1 symbol)
    (cond ((special-operator-p symbol) (write-string " (special operator)"))
          ((macro-function symbol) (write-string " (macro)"))
          ((fboundp symbol) (write-string " (function)")))
    (when (boundp symbol) (write-string " (bound)")))
  (fresh-line)
  (values))

;;; Describe

(defgeneric describe-object (object stream)
  (:documentation "Writes a description of OBJECT to STREAM."))

(defmethod describe-object ((object t) stream)
  (let ((*print-pretty* t))
    (format stream "~&~S is of type ~S.~%" object (type-of object))))

(defmethod describe-object ((object symbol) stream)
  (format stream "~&~S is a symbol.~%" object)
  (when (boundp object) (format stream "  Its value is ~S.~%" (symbol-value object)))
  (when (fboundp object)
    (format stream "  It names a ~A.~%"
            (cond ((special-operator-p object) "special operator")
                  ((macro-function object) "macro")
                  (t "function"))))
  (let ((documentation (documentation object 'function)))
    (when documentation (format stream "  Documentation: ~A~%" documentation))))

(defmethod describe-object ((object standard-object) stream)
  (format stream "~&~S is an instance of ~S.~%" object (class-name (class-of object)))
  (dolist (slot (mapcar #'%slot-name (%class-slots (class-of object))))
    (format stream "  ~S: ~:[unbound~;~:*~S~]~%" slot
            (if (slot-boundp object slot) (list (slot-value object slot)) nil))))

(defun describe (object &optional stream)
  "Writes a description of OBJECT to STREAM, by DESCRIBE-OBJECT."
  (let ((stream (cond ((null stream) *standard-output*) ((eq stream t) *terminal-io*) (t stream))))
    (describe-object object stream)
    (values)))

(defun inspect (object)
  "Describes OBJECT: Core has no interactive inspector."
  (describe object)
  (values))

;;; Trace. A traced function is replaced by one that reports its calls and
;;; values on *TRACE-OUTPUT*; untracing restores it.

(defvar *%traced* nil "The traced function names and their original functions.")
(defvar *%trace-depth* 0)

(defun %trace (name)
  (unless (assoc name *%traced* :test #'equal)
    (let ((original (fdefinition name)))
      (push (cons name original) *%traced*)
      (setf (fdefinition name)
            (lambda (&rest arguments)
              (let ((depth *%trace-depth*))
                (format *trace-output* "~&~V@T~D: ~S~%" (* 2 depth) depth (cons name arguments))
                (let ((values (let ((*%trace-depth* (+ depth 1))) (multiple-value-list (apply original arguments)))))
                  (format *trace-output* "~&~V@T~D: ~S returned~{ ~S~}~%" (* 2 depth) depth name values)
                  (values-list values)))))))
  name)

(defun %untrace (name)
  (let ((entry (assoc name *%traced* :test #'equal)))
    (when entry
      (setf (fdefinition name) (cdr entry))
      (setq *%traced* (remove entry *%traced*)))
    name))

(defmacro trace (&rest names)
  "Traces the functions NAMES; with no names, returns the traced names."
  (if names
      `(mapcar #'%trace ',names)
      '(mapcar #'car *%traced*)))

(defmacro untrace (&rest names)
  "Untraces the functions NAMES, or all traced functions."
  (if names
      `(mapcar #'%untrace ',names)
      '(mapcar #'%untrace (mapcar #'car *%traced*))))

(defmacro step (form)
  "Evaluates FORM: Core has no stepper."
  form)

;;; Disassemble: the instructions of the VLM in the code of a function.

(defun %instruction-of-opcode (opcode)
  (find opcode *vlm-instructions* :key #'second))

(defun %read-operand (octets index bits signed)
  "The operand of BITS bits at INDEX of OCTETS, little-endian."
  (let ((value 0))
    (dotimes (i (floor bits 8))
      (setq value (+ value (ash (aref octets (+ index i)) (* 8 i)))))
    (if (and signed (>= value (ash 1 (- bits 1)))) (- value (ash 1 bits)) value)))

(defun disassemble (function)
  "Writes the instructions of the VLM of FUNCTION, a function or the name of
one, to *STANDARD-OUTPUT*."
  (let* ((function (cond ((functionp function) function)
                         ((and (consp function) (eq (car function) 'lambda)) (compile nil function))
                         (t (fdefinition function))))
         (code (%object-ref function 0))
         (octets (%code-octets code))
         (index 0))
    (loop (when (>= index (length octets)) (return))
          (let ((instruction (%instruction-of-opcode (aref octets index))))
            (format t "~&~6D  " index)
            (if (null instruction)
                (progn (format t "(octet ~D)~%" (aref octets index)) (setq index (+ index 1)))
                (progn
                  (format t "~(~A~)" (first instruction))
                  (setq index (+ index 1))
                  (dolist (operand (cddr instruction))
                    (format t " ~D" (%read-operand octets index (first operand) (eq (second operand) :signed)))
                    (setq index (+ index (floor (first operand) 8))))
                  (terpri)))))
    nil))

;;; Modules (CLHS 25.2)

(defvar *modules* nil "The names of the modules provided, as strings.")

(defun provide (module-name)
  "Adds MODULE-NAME to *MODULES*."
  (pushnew (string module-name) *modules* :test #'string=)
  t)

(defun require (module-name &optional pathnames)
  "Loads the files PATHNAMES, unless the module MODULE-NAME is provided."
  (let ((name (string module-name)))
    (unless (member name *modules* :test #'string=)
      (unless pathnames (error "No pathnames are given to load the module ~S." name))
      (dolist (pathname (if (listp pathnames) pathnames (list pathnames)))
        (load pathname)))
    (values)))

;;; The environment and the machine (CLHS 25.1)

(defun short-site-name () nil)
(defun long-site-name () nil)
(defun machine-instance ()
  "The name of the host computer, from the environment, or NIL."
  (or (%getenv "COMPUTERNAME") (%getenv "HOSTNAME")))
(defun machine-version () nil)
(defun software-version () nil)

(defun ed (&optional x)
  "Signals an error: Core has no editor."
  (error "Core has no editor to edit ~S." x))

(defvar *%dribble* nil "The stream of the transcript of DRIBBLE, or NIL.")

(defun dribble (&optional pathname)
  "Starts a transcript of output to PATHNAME, or ends it."
  (cond (pathname
         (setq *%dribble* (open pathname :direction :output :if-exists :append :if-does-not-exist :create))
         (setq *standard-output* (make-broadcast-stream *standard-output* *%dribble*)))
        (*%dribble*
         (setq *standard-output* (car (broadcast-stream-streams *standard-output*)))
         (close *%dribble*)
         (setq *%dribble* nil)))
  (values))

(defun break (&optional (format-control "Break") &rest format-arguments)
  "Enters the debugger with a restart CONTINUE that returns NIL."
  (with-simple-restart (continue "Return from BREAK.")
    (let ((*debugger-hook* nil))
      (invoke-debugger (make-condition 'simple-condition :format-control format-control
                                                         :format-arguments format-arguments))))
  nil)

(defun %ask (control arguments answers)
  "Asks the question of CONTROL and ARGUMENTS on *QUERY-IO* until a line of
ANSWERS is given; returns whether it was the first."
  (loop (fresh-line *query-io*)
        (when control (apply #'format *query-io* control arguments))
        (format *query-io* " (~A or ~A) " (first answers) (second answers))
        (finish-output *query-io*)
        (let ((line (string-trim " " (read-line *query-io*))))
          (cond ((string-equal line (first answers)) (return t))
                ((string-equal line (second answers)) (return nil))))))

(defun y-or-n-p (&optional control &rest arguments)
  "Asks a question to be answered y or n; returns whether the answer was y."
  (%ask control arguments '("y" "n")))

(defun yes-or-no-p (&optional control &rest arguments)
  "Asks a question to be answered yes or no; returns whether it was yes."
  (%ask control arguments '("yes" "no")))

(defvar *macroexpand-hook* #'funcall
  "The function MACROEXPAND-1 calls with a macro function, a form and an
environment.")

(defun macroexpand-1 (form &optional environment)
  "Expands FORM once if it is a macro form, by *MACROEXPAND-HOOK*, or a symbol
macro; returns the expansion and whether FORM was expanded."
  (cond ((and (symbolp form) form)
         (let ((local (and environment (symbol-macro-entry form environment))))
           (cond (local (values (caddr local) t))
                 ((and (not (and environment (assq form (environment-variables environment))))
                       (get form '%symbol-macro))
                  (values (car (get form '%symbol-macro)) t))
                 (t (values form nil)))))
        (t (let ((expander (and (consp form) (symbolp (car form)) (get (car form) '%macro-function))))
             (if expander
                 (values (funcall *macroexpand-hook* expander form environment) t)
                 (values form nil))))))

(defmacro define-symbol-macro (symbol expansion)
  "Makes SYMBOL, wherever it is not bound lexically, stand for EXPANSION."
  (when (or (get symbol '%special) (constantp symbol))
    (error 'program-error))
  `(eval-when (:compile-toplevel :load-toplevel :execute)
     (%put ',symbol '%symbol-macro (list ',expansion))
     ',symbol))

;;; Printing readably an object that cannot be read back (CLHS
;;; PRINT-NOT-READABLE)

(define-condition print-not-readable (error)
  ((object :initarg :object :reader print-not-readable-object))
  (:report (lambda (condition stream)
             (let ((*print-readably* nil))
               (format stream "~S cannot be printed readably." (print-not-readable-object condition))))))
