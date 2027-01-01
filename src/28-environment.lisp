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
;;; 25.1.4.2). The local time zone is that of the host (plan decision 2.12):
;;; on Linux, from the variable TZ or the file /etc/localtime, in the format
;;; TZif (tzfile(5), RFC 9636), with the rules of POSIX TZ strings; on Windows,
;;; from the information that the primitive TIME-ZONE gives, whose rules are
;;; those of the current year. The rule is read once in each process. A time
;;; zone of Common Lisp counts hours west of Greenwich, and excludes daylight
;;; saving time.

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

;;; Rules of time zones. A rule is (:FIXED OFFSET), (:RULE STANDARD DAYLIGHT
;;; START END) or (:TZIF TRANSITIONS TYPES FOOTER INITIAL). OFFSET, STANDARD and
;;; DAYLIGHT are offsets in seconds west of Greenwich. START and END are the
;;; dates (MONTH WEEK WEEKDAY SECONDS), (:JULIAN DAY SECONDS) or (:DAY DAY
;;; SECONDS) on which daylight saving time begins, in local standard time, and
;;; ends, in local daylight time. TRANSITIONS is a vector of Unix times, and
;;; TYPES a vector of (OFFSET DAYLIGHTP TYPE) for each transition, where
;;; OFFSET is in seconds east of Greenwich; FOOTER is the rule after the last
;;; transition, or NIL; and INITIAL is the type before the first transition.

(defconstant +unix-epoch+ (* +days-1900-to-1970+ 86400)
  "The universal time of 1970-01-01 00:00 GMT.")

(defun %day-of-week-sunday (days)
  "The day of the week, 0 for Sunday, of the date DAYS days after 1970-01-01."
  (mod (+ days 4) 7))

(defun %rule-date-seconds (date year)
  "The seconds from 1970-01-01 to the local time of DATE in YEAR."
  (let ((days (case (car date)
                ((:julian) (+ (%civil-to-days year 1 1) (- (second date) 1)
                            (if (and (> (second date) 59) (%leap-year-p year)) 1 0)))
                ((:day) (+ (%civil-to-days year 1 1) (second date)))
                (t (destructuring-bind (month week weekday seconds) date
                     (declare (ignore seconds))
                     (let* ((first (%civil-to-days year month 1))
                            (day (+ first (mod (- weekday (%day-of-week-sunday first)) 7)
                                    (* 7 (- week 1))))
                            (next (if (= month 12)
                                      (%civil-to-days (+ year 1) 1 1)
                                      (%civil-to-days year (+ month 1) 1))))
                       (loop while (>= day next) do (decf day 7))
                       day))))))
    (+ (* days 86400) (car (last date)))))

(defun %leap-year-p (year)
  (and (zerop (mod year 4)) (or (plusp (mod year 100)) (zerop (mod year 400)))))

(defun %posix-rule-offset (rule unix-time)
  "The offset in seconds east of Greenwich, and whether daylight saving time is
in effect, at UNIX-TIME under the :RULE RULE."
  (destructuring-bind (standard daylight start end) (cdr rule)
    (let* ((year (nth-value 0 (%days-to-civil (floor (- unix-time standard) 86400))))
           (begin (+ (%rule-date-seconds start year) standard))
           (finish (+ (%rule-date-seconds end year) daylight))
           (daylightp (if (< begin finish)
                          (and (<= begin unix-time) (< unix-time finish))
                          (not (and (<= finish unix-time) (< unix-time begin))))))
      (values (- (if daylightp daylight standard)) daylightp))))

(defun %zone-offset (rule unix-time)
  "The offset in seconds east of Greenwich at UNIX-TIME under RULE, whether
daylight saving time is in effect, and the offset of standard time, in
seconds east."
  (ecase (car rule)
    (:fixed (values (- (second rule)) nil (- (second rule))))
    (:rule (multiple-value-bind (offset daylightp) (%posix-rule-offset rule unix-time)
             (values offset daylightp (- (second rule)))))
    (:tzif
     (destructuring-bind (transitions types footer initial) (cdr rule)
       (let ((count (length transitions)))
         (if (and footer (plusp count) (>= unix-time (aref transitions (- count 1))))
             (%zone-offset footer unix-time)
             (let ((index (%transition-index transitions unix-time)))
               (destructuring-bind (offset daylightp type) (if (minusp index) initial (aref types index))
                 (declare (ignore type))
                 (values offset daylightp
                         (if daylightp
                             (or (loop for i downfrom index to 0
                                       for entry = (aref types i)
                                       unless (second entry) return (first entry))
                                 (- offset 3600))
                             offset))))))))))

(defun %transition-index (transitions unix-time)
  "The index of the last of TRANSITIONS at or before UNIX-TIME, or -1."
  (let ((low 0) (high (length transitions)))
    (loop while (< low high)
          do (let ((middle (floor (+ low high) 2)))
               (if (<= (aref transitions middle) unix-time)
                   (setq low (+ middle 1))
                   (setq high middle))))
    (- low 1)))

;;; POSIX TZ strings (the rules of TZ, and the footers of TZif files).

(defun %parse-tz-string (string)
  "The rule of the POSIX TZ string STRING, or NIL when it is not one."
  (let ((position 0) (end (length string)))
    (labels ((peek () (and (< position end) (char string position)))
             (name ()
               (cond ((eql (peek) #\<)
                      (let ((close (position #\> string :start position)))
                        (and close (setq position (+ close 1)))))
                     (t (let ((start position))
                          (loop while (and (peek) (alpha-char-p (peek))) do (incf position))
                          (>= (- position start) 3)))))
             (number ()
               (let ((start position))
                 (loop while (and (peek) (digit-char-p (peek))) do (incf position))
                 (and (> position start) (parse-integer string :start start :end position))))
             (clock (signed)
               (let ((sign 1))
                 (when (and signed (member (peek) '(#\+ #\-)))
                   (when (eql (peek) #\-) (setq sign -1))
                   (incf position))
                 (let ((hours (number)) (minutes 0) (seconds 0))
                   (and hours
                        (progn
                          (when (eql (peek) #\:)
                            (incf position) (setq minutes (or (number) 0))
                            (when (eql (peek) #\:) (incf position) (setq seconds (or (number) 0))))
                          (* sign (+ (* hours 3600) (* minutes 60) seconds)))))))
             (date ()
               (let ((date (cond ((eql (peek) #\J) (incf position) (list :julian (number)))
                                 ((eql (peek) #\M)
                                  (incf position)
                                  (let ((month (number)))
                                    (incf position)
                                    (let ((week (number)))
                                      (incf position)
                                      (list month week (number)))))
                                 (t (list :day (number))))))
                 (append date (list (if (eql (peek) #\/) (progn (incf position) (clock t)) 7200))))))
      (unless (name) (return-from %parse-tz-string nil))
      (let ((standard (clock t)))
        (unless standard (return-from %parse-tz-string nil))
        (if (null (peek))
            (list :fixed standard)
            (progn
              (unless (name) (return-from %parse-tz-string nil))
              (let ((daylight (if (member (peek) '(nil #\,)) (- standard 3600) (clock t))))
                (if (eql (peek) #\,)
                    (progn (incf position)
                           (let ((start (date)))
                             (incf position)
                             (list :rule standard daylight start (date))))
                    (list :rule standard daylight '(3 2 0 7200) '(11 1 0 7200))))))))))

;;; TZif files.

(defun %octets-integer (octets start count signed)
  "The big-endian integer of COUNT octets of OCTETS from START."
  (let ((value 0))
    (dotimes (i count)
      (setq value (+ (* value 256) (aref octets (+ start i)))))
    (if (and signed (>= value (ash 1 (- (* 8 count) 1))))
        (- value (ash 1 (* 8 count)))
        value)))

(defun %parse-tzif (octets)
  "The rule of the TZif file whose contents are OCTETS, or NIL."
  (unless (and (> (length octets) 44) (equal (map 'string #'code-char (subseq octets 0 4)) "TZif"))
    (return-from %parse-tzif nil))
  (flet ((counts (start)
           (loop for i below 6 collect (%octets-integer octets (+ start 20 (* 4 i)) 4 nil))))
    (let* ((version (aref octets 4))
           (start 0)
           (size 4))
      (when (>= version (char-code #\2))
        (destructuring-bind (utc standard leaps times types characters) (counts 0)
          (setq start (+ 44 (* times 5) (* types 6) characters (* leaps 8) standard utc)
                size 8)))
      (destructuring-bind (utc standard leaps times type-count characters) (counts start)
        (let* ((data (+ start 44))
               (transitions (make-array times))
               (types (make-array (max times 1)))
               (records (make-array type-count))
               (after-indices (+ data (* times size)))
               (after-records (+ after-indices times (* type-count 6)))
               (end (+ after-records characters (* leaps (+ size 4)) standard utc)))
          (dotimes (i type-count)
            (let ((at (+ after-indices times (* i 6))))
              (setf (aref records i) (list (%octets-integer octets at 4 t) (plusp (aref octets (+ at 4))) i))))
          (dotimes (i times)
            (setf (aref transitions i) (%octets-integer octets (+ data (* i size)) size t))
            (setf (aref types i) (aref records (aref octets (+ after-indices i)))))
          (when (zerop times) (setf (aref types 0) (aref records 0)))
          (let ((footer (and (= size 8) (< (+ end 1) (length octets))
                             (let ((close (position 10 octets :start (+ end 1))))
                               (and close (> close (+ end 1))
                                    (%parse-tz-string (map 'string #'code-char
                                                           (subseq octets (+ end 1) close))))))))
            (list :tzif transitions types footer (aref records 0))))))))

(defun %file-octets (path)
  "The contents of the file PATH, as a vector of octets, or NIL."
  (ignore-errors
   (with-open-file (stream path :element-type '(unsigned-byte 8))
     (let ((octets (make-array (file-length stream) :element-type '(unsigned-byte 8))))
       (read-sequence octets stream)
       octets))))

;;; The rule of the host.

(defun %windows-time-zone-rule ()
  "The rule of the time zone of Windows, from TIME_ZONE_INFORMATION."
  (let* ((octets (make-array 172 :element-type '(unsigned-byte 8)))
         (count (%os-time-zone octets)))
    (unless (eql count 172) (return-from %windows-time-zone-rule '(:fixed 0)))
    (flet ((integer (at size)
             (let ((value 0))
               (dotimes (i size) (setq value (+ value (ash (aref octets (+ at i)) (* 8 i)))))
               (if (>= value (ash 1 (- (* 8 size) 1))) (- value (ash 1 (* 8 size))) value)))
           (date (at)
             (list (aref octets (+ at 2)) (aref octets (+ at 6)) (aref octets (+ at 4))
                   (+ (* 3600 (aref octets (+ at 8))) (* 60 (aref octets (+ at 10)))))))
      (let ((standard (* 60 (+ (integer 0 4) (integer 84 4))))
            (daylight (* 60 (+ (integer 0 4) (integer 168 4)))))
        (if (zerop (aref octets 154))
            (list :fixed standard)
            (list :rule standard daylight (date 152) (date 68)))))))

(defvar *%time-zone-rule* nil
  "The rule of the local time zone, once read; NIL before. It is read once in
each process, as the C libraries read it, and SAVE-IMAGE clears it.")

(defun %read-local-time-zone-rule ()
  "The rule of the local time zone of the host, read from the host."
  (if (%host-windows-p)
      (%windows-time-zone-rule)
      (let* ((tz (%getenv "TZ"))
             (name (if (and tz (plusp (length tz)) (char= (char tz 0) #\:)) (subseq tz 1) tz))
             (path (cond ((null tz) "/etc/localtime")
                         ((zerop (length name)) nil)
                         ((char= (char name 0) #\/) name)
                         (t (concatenate 'string "/usr/share/zoneinfo/" name)))))
        (or (and path (let ((octets (%file-octets path))) (and octets (%parse-tzif octets))))
            (and name (%parse-tz-string name))
            '(:fixed 0)))))

(defun %local-time-zone-rule ()
  "The rule of the local time zone of the host."
  (or *%time-zone-rule* (setq *%time-zone-rule* (%read-local-time-zone-rule))))

(defun %local-zone (universal-time)
  "The offset of the local time from Greenwich at UNIVERSAL-TIME, in seconds
east, whether daylight saving time is in effect, and the time zone of Common
Lisp of local standard time."
  (multiple-value-bind (offset daylightp standard)
      (%zone-offset (%local-time-zone-rule) (- universal-time +unix-epoch+))
    (values offset daylightp (/ (- standard) 3600))))

(defun decode-universal-time (universal-time &optional time-zone)
  "The second, minute, hour, date, month, year, day of the week (0 for Monday),
whether daylight saving time is in effect, and the time zone of
UNIVERSAL-TIME, in TIME-ZONE or the local time zone."
  (unless (and (integerp universal-time) (>= universal-time 0))
    (error 'type-error :datum universal-time :expected-type '(integer 0 *)))
  (multiple-value-bind (offset daylightp zone)
      (if time-zone
          (values (- (* (%check-time-zone time-zone) 3600)) nil time-zone)
          (%local-zone universal-time))
    (multiple-value-bind (days second-of-day) (floor (+ universal-time offset) 86400)
      (multiple-value-bind (year month date) (%days-to-civil (- days +days-1900-to-1970+))
        (values (mod second-of-day 60) (mod (floor second-of-day 60) 60) (floor second-of-day 3600)
                date month year (mod days 7) daylightp zone)))))

(defun encode-universal-time (second minute hour date month year &optional time-zone)
  "The universal time of the moment given, in TIME-ZONE or the local time
zone. A YEAR below 100 is the year within fifty years of the current year
that ends with those digits."
  (let* ((zone (and time-zone (%check-time-zone time-zone)))
         (year (if (< year 100)
                   (let* ((current (nth-value 5 (decode-universal-time (get-universal-time))))
                          (candidate (+ year (* 100 (floor current 100)))))
                     (cond ((> (- candidate current) 50) (- candidate 100))
                           ((> (- current candidate) 50) (+ candidate 100))
                           (t candidate)))
                   year)))
    (let ((local (+ (* (+ (%civil-to-days year month date) +days-1900-to-1970+) 86400)
                    (* hour 3600) (* minute 60) second)))
      (if time-zone
          (+ local (* zone 3600))
          ;; The offset at the local time read as universal, then at the
          ;; universal time that offset gives.
          (- local (%local-zone (- local (%local-zone local))))))))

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
  "The external format of STREAM: :UTF-8 for a file stream; for a broadcast
stream, that of its last component, or :DEFAULT when it has none (CLHS,
MAKE-BROADCAST-STREAM)."
  (unless (streamp stream) (error 'type-error :datum stream :expected-type 'stream))
  (if (eq (%stream-kind stream) :broadcast)
      (let ((last (car (last (%structure-ref stream 14)))))
        (if last (stream-external-format last) :default))
      :utf-8))

(defun file-string-length (stream object)
  "The number of octets that writing the character or string OBJECT to the
file stream STREAM would write."
  (when (and (streamp stream) (eq (%stream-kind stream) :synonym))
    (setq stream (%synonym-target stream)))
  ;; A broadcast stream answers for its last stream, or 1 when it has none
  ;; (CLHS, MAKE-BROADCAST-STREAM).
  (when (and (streamp stream) (eq (%stream-kind stream) :broadcast))
    (let ((last (car (last (%structure-ref stream 14)))))
      (return-from file-string-length (if last (file-string-length last object) 1))))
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
  (format stream "~&~S is an instance of ~S.~%" object (%class-name (class-of object)))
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

(defvar *image-pathname* nil
  "The truename of the image from which Core was started, or NIL when Core was
started from its seed or the image cannot be found.")

(defun %contrib-directory ()
  "The directory of the modules distributed with Core: contrib/ in the
directory named by the environment variable EIGENLISP_HOME, or else in the
directory of the image; NIL when neither is known."
  (let ((home (getenv "EIGENLISP_HOME")))
    (cond ((and home (plusp (length home)))
           (merge-pathnames "contrib/" (parse-native-namestring home :as-directory t)))
          (*image-pathname*
           (merge-pathnames "contrib/" (make-pathname :name nil :type nil :version nil
                                                       :defaults *image-pathname*))))))

(defun %contrib-module-provider (name)
  "Loads the module NAME from the directory of the modules of Core: the file of
its name in lower case and of type efasl, or else of type lisp. Returns true
when it loads one, and NIL otherwise."
  (let ((directory (%contrib-directory)))
    (when directory
      (dolist (type '("efasl" "lisp") nil)
        (let ((file (probe-file (make-pathname :name (string-downcase name) :type type
                                               :defaults directory))))
          (when file
            (load file)
            (return t)))))))

(defvar *module-provider-functions* (list '%contrib-module-provider)
  "The functions that REQUIRE calls in order, each with the name of a module, a
string, when it is given no pathnames, until one returns true: each loads the
module and returns true, or returns NIL. By default, the modules distributed
with Core are loaded from its directory of modules (see %CONTRIB-DIRECTORY).")

(defun require (module-name &optional pathnames)
  "Loads the module MODULE-NAME, unless it is provided: from the files
PATHNAMES, or, when none are given, by the first function of
*MODULE-PROVIDER-FUNCTIONS* that loads it. An error is signaled when none
does (CLHS, REQUIRE: without PATHNAMES, the mechanism is
implementation-dependent)."
  (let ((name (string module-name)))
    (unless (member name *modules* :test #'string=)
      (if pathnames
          (dolist (pathname (if (listp pathnames) pathnames (list pathnames)))
            (load pathname))
          (unless (some (lambda (provider) (funcall provider name)) *module-provider-functions*)
            (error "No provider of modules loads the module ~S." name))))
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
  "Expands FORM once if it is a macro form, global or local in ENVIRONMENT, by
*MACROEXPAND-HOOK*, or a symbol macro; returns the expansion and whether FORM
was expanded."
  (cond ((and (symbolp form) form)
         (let ((local (and environment (symbol-macro-entry form environment))))
           (cond (local (values (caddr local) t))
                 ((and (not (and environment (assq form (environment-variables environment))))
                       (get form '%symbol-macro))
                  (values (car (get form '%symbol-macro)) t))
                 (t (values form nil)))))
        (t (let ((expander (and (consp form) (symbolp (car form)) (find-macro (car form) environment))))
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
