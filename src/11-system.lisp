;;;; 11-system.lisp
;;;; The interface to the operating system.
;;;;
;;;; Copyright (c) 2026 The EigenLisp Contributors. MIT License.
;;;;
;;;; Core reaches the host through the instructions of the system interface of
;;;; the VLM, each of which calls a routine of the operating-system layer of the
;;;; kernel. An instruction that fails returns a negated error number of the
;;;; host, which %CHECK-SYSTEM-RESULT signals as an error. Paths and other
;;;; strings are passed as vectors of UTF-8 octets ended by a zero octet.

;;; Modes of opening, as bits: read, write, create, truncate, append, and
;;; create only a new file.
(defconstant +open-read+ 1)
(defconstant +open-write+ 2)
(defconstant +open-create+ 4)
(defconstant +open-truncate+ 8)
(defconstant +open-append+ 16)
(defconstant +open-exclusive+ 32)

(defun %host-windows-p () (= (%os-host-system) 1))

(defvar *linux-error-messages*
  '((1 . "Operation not permitted") (2 . "No such file or directory") (3 . "No such process")
    (4 . "Interrupted system call") (5 . "Input/output error") (9 . "Bad file descriptor")
    (10 . "No child processes") (11 . "Resource temporarily unavailable") (12 . "Cannot allocate memory")
    (13 . "Permission denied") (17 . "File exists") (20 . "Not a directory") (21 . "Is a directory")
    (22 . "Invalid argument") (24 . "Too many open files") (28 . "No space left on device")
    (32 . "Broken pipe") (39 . "Directory not empty") (98 . "Address already in use")
    (104 . "Connection reset by peer") (110 . "Connection timed out") (111 . "Connection refused")
    (113 . "No route to host"))
  "Messages of the error numbers of Linux.")

(defvar *windows-error-messages*
  '((2 . "The system cannot find the file specified") (3 . "The system cannot find the path specified")
    (5 . "Access is denied") (6 . "The handle is invalid") (32 . "The file is in use by another process")
    (80 . "The file exists") (87 . "The parameter is incorrect") (183 . "The file already exists")
    (10048 . "Address already in use") (10054 . "Connection reset by peer")
    (10060 . "Connection timed out") (10061 . "Connection refused"))
  "Messages of the error codes of Windows.")

(define-condition operating-system-error (error)
  ((operation :initarg :operation :reader operating-system-error-operation)
   (code :initarg :code :reader operating-system-error-code))
  (:report (lambda (condition stream)
             (let ((code (operating-system-error-code condition)))
               (format stream "~A failed: ~A (error ~D)." (operating-system-error-operation condition)
                       (or (cdr (assoc code (if (%host-windows-p) *windows-error-messages* *linux-error-messages*)))
                           "unknown error")
                       code)))))

(define-condition operating-system-file-error (operating-system-error file-error) ()
  (:documentation "The failure of an operation of the operating system on a named
file or directory: a FILE-ERROR, as the standard requires of the functions on
files (CLHS 20.2), and an OPERATING-SYSTEM-ERROR, which gives the code."))

(defun %check-system-result (result operation &optional pathname)
  "RESULT, unless it is negative, when an error is signaled for OPERATION: of
type OPERATING-SYSTEM-FILE-ERROR, with PATHNAME, when PATHNAME is given, and
otherwise of type OPERATING-SYSTEM-ERROR."
  (cond ((not (minusp result)) result)
        (pathname (error 'operating-system-file-error :operation operation :code (- result)
                                                      :pathname pathname))
        (t (error 'operating-system-error :operation operation :code (- result)))))
;;; Octets: strings are passed to the system as UTF-8, ended by a zero octet.

(defun %string-octets (string &optional (terminate t))
  (let ((octets nil))
    (dotimes (i (length string))
      (dolist (octet (%utf-8-octets (char-code (char string i)))) (push octet octets)))
    (when terminate (push 0 octets))
    (%list-to-octets (nreverse octets))))

(defun %octets-string (octets &optional (start 0) (end (length octets)))
  "Decodes the UTF-8 octets of OCTETS from START to END."
  (let ((codes nil) (i start))
    (loop (when (>= i end) (return (map 'string #'code-char (nreverse codes))))
          (let* ((octet (aref octets i))
                 (count (cond ((< octet 128) 0) ((< octet 224) 1) ((< octet 240) 2) (t 3)))
                 (code (cond ((< octet 128) octet) ((< octet 224) (logand octet 31))
                             ((< octet 240) (logand octet 15)) (t (logand octet 7)))))
            (dotimes (k count)
              (setq i (+ i 1))
              (when (< i end) (setq code (logior (ash code 6) (logand (aref octets i) 63)))))
            (push code codes)
            (setq i (+ i 1))))))

(defun %make-octet-buffer (size) (make-array size :element-type '(unsigned-byte 8) :initial-element 0))

;;; Little-endian integers in vectors of octets.
(defun %octets-ref (octets index size)
  (let ((value 0))
    (dotimes (k size value) (setq value (logior value (ash (aref octets (+ index k)) (* 8 k)))))))
(defun %octets-set (octets index size value)
  (dotimes (k size value) (setf (aref octets (+ index k)) (logand (ash value (* -8 k)) 255))))
(defun %octets-ref-signed (octets index size)
  (let ((value (%octets-ref octets index size)))
    (if (>= value (ash 1 (- (* 8 size) 1))) (- value (ash 1 (* 8 size))) value)))


;;; Files

(defun %open-file-descriptor (path mode)
  "A descriptor of the file PATH opened in MODE, a combination of the bits
+OPEN-READ+ and the others."
  (%check-system-result (%open-file (%string-octets path) mode) (format nil "Opening ~S" path) path))
(defun %close-file-descriptor (descriptor) (%close-file descriptor))

(defun %read-into (descriptor buffer start count)
  "Reads at most COUNT octets from DESCRIPTOR into BUFFER at START; returns the
number read, 0 at the end of the file."
  (%check-system-result (%read-octets descriptor buffer start (+ start count)) "Reading"))

(defun %write-all (descriptor octets)
  "Writes all of OCTETS to DESCRIPTOR."
  (let ((start 0) (length (length octets)))
    (loop (when (>= start length) (return length))
          (setq start (+ start (%check-system-result (%write-octets descriptor octets start length) "Writing"))))))

(defun %file-position-of (descriptor &optional position)
  (%os-file-seek descriptor (or position 0) (if position 0 1)))

;;; The status of a file: a list (KIND SIZE MODIFIED), KIND being :FILE,
;;; :DIRECTORY or :OTHER and MODIFIED in nanoseconds since 1970; NIL when
;;; there is no such file.
(defun %file-status (path)
  (let ((buffer (%make-octet-buffer 24)))
    (if (minusp (%os-file-status (%string-octets path) buffer))
        nil
        (list (case (%octets-ref buffer 0 8) ((1) :file) ((2) :directory) (t :other))
              (%octets-ref buffer 8 8)
              (%octets-ref buffer 16 8)))))

(defun %current-directory ()
  (let* ((buffer (%make-octet-buffer 4096))
         (length (%check-system-result (%os-current-directory buffer) "Reading the current directory")))
    (%octets-string buffer 0 length)))

(defun %directory-entries (path)
  "The names of the entries of the directory PATH, without . and .."
  (let ((handle (%check-system-result (%os-open-directory (%string-octets path))
                                      (format nil "Opening the directory ~S" path) path))
        (buffer (%make-octet-buffer 8192))
        (names nil))
    (unwind-protect
         (loop (let ((count (%check-system-result (%os-read-directory handle buffer) "Reading a directory"))
                     (start 0))
                 (when (= count 0) (return))
                 (dotimes (i count)
                   (when (= (aref buffer i) 0)
                     (let ((name (%octets-string buffer start i)))
                       (unless (member name '("." "..") :test #'string=) (push name names)))
                     (setq start (+ i 1))))))
      (%os-close-directory handle))
    (nreverse names)))

(defun %delete-file (path)
  (%check-system-result (%os-delete-file (%string-octets path)) (format nil "Deleting ~S" path) path))
(defun %rename-file (from to)
  (%check-system-result (%os-rename-file (%string-octets from) (%string-octets to))
                        (format nil "Renaming ~S" from) from))
(defun %make-directory (path)
  (let ((result (%os-make-directory (%string-octets path))))
    (unless (%file-status path)
      (%check-system-result result (format nil "Making the directory ~S" path) path))))
(defun %change-directory (path)
  (%check-system-result (%os-change-directory (%string-octets path)) (format nil "Changing to ~S" path) path))

;;; Time

(defun %clock (clock)
  "The time of CLOCK, 0 for real time or 1 for monotonic time, in
nanoseconds."
  (%os-clock clock))

(defconstant internal-time-units-per-second 1000000)
(defun get-internal-real-time ()
  "The real time in internal time units, from an arbitrary start."
  (values (floor (%clock 1) 1000)))
(defun get-internal-run-time ()
  "The run time in internal time units, from an arbitrary start; Core gives
the real time."
  (values (floor (%clock 1) 1000)))
;;; Universal time counts seconds from 1900; the host's real time from 1970.
(defun get-universal-time () (+ (floor (%clock 0) 1000000000) 2208988800))

(defun sleep (seconds) (%os-sleep (round (* seconds 1000000000))) nil)

(defun %report-time (start)
  "Writes to *TRACE-OUTPUT* the real time since the internal real time START."
  (format *trace-output* "~&Evaluation took ~D microseconds of real time.~%" (- (get-internal-real-time) start)))

(defmacro time (form)
  "Evaluates FORM, writes the real time it took to *TRACE-OUTPUT*, and returns
its values."
  (let ((start (gensym "START")))
    `(let ((,start (get-internal-real-time)))
       (multiple-value-prog1 ,form (%report-time ,start)))))

;;; The environment of the process

(defun %read-whole-file (path)
  "The octets of the file PATH, read to its end."
  (let ((descriptor (%open-file-descriptor path +open-read+))
        (chunks nil))
    (unwind-protect
         (loop (let* ((buffer (%make-octet-buffer 4096))
                      (count (%read-into descriptor buffer 0 4096)))
                 (when (= count 0) (return))
                 (push (subseq buffer 0 count) chunks)))
      (%close-file-descriptor descriptor))
    (let* ((chunks (nreverse chunks))
           (octets (%make-octet-buffer (reduce #'+ (mapcar #'length chunks))))
           (start 0))
      (dolist (chunk chunks octets)
        (replace octets chunk :start1 start)
        (setq start (+ start (length chunk)))))))

(defun %host-string (reader)
  "The string that READER, a function of a vector of octets that returns the
length of the string, copies to the vector."
  (let* ((buffer (%make-octet-buffer 4096))
         (length (funcall reader buffer)))
    (when (> length 4096)
      (setq buffer (%make-octet-buffer length))
      (funcall reader buffer))
    (%octets-string buffer 0 length)))

(defun %command-line ()
  "The arguments of the command line of the process, as strings, the name of
the program first."
  (let ((arguments nil))
    (dotimes (i (%os-argument-count) (nreverse arguments))
      (push (%host-string (lambda (buffer) (%os-argument i buffer))) arguments))))
(defun %environment ()
  (let ((entries nil))
    (dotimes (i (%os-environment-count) (nreverse entries))
      (push (%host-string (lambda (buffer) (%os-environment-entry i buffer))) entries))))
(defun %getenv (name)
  (let ((prefix (concatenate 'string name "=")))
    (dolist (entry (%environment) nil)
      (when (and (>= (length entry) (length prefix)) (string= prefix entry :end2 (length prefix)))
        (return (subseq entry (length prefix)))))))

;;; Processes

(defun %pipe ()
  "Makes a pipe; returns its descriptors for reading and for writing."
  (let ((buffer (%make-octet-buffer 16)))
    (%check-system-result (%os-make-pipe buffer) "Making a pipe")
    (values (%octets-ref buffer 0 8) (%octets-ref buffer 8 8))))

(defun %null-device () (if (%host-windows-p) "NUL" "/dev/null"))

(defun %search-path (program)
  "The path of the executable PROGRAM: PROGRAM itself when it names a
directory, otherwise the first match in the directories of PATH."
  (if (or (find #\/ program) (find #\\ program))
      program
      (let* ((windows (%host-windows-p))
             (separator (if windows #\; #\:))
             (path (or (%getenv (if windows "Path" "PATH")) (%getenv "PATH") "/usr/bin:/bin"))
             (start 0))
        (loop (let* ((end (or (position separator path :start start) (length path)))
                     (directory (subseq path start end)))
                (dolist (suffix (if windows '(".exe" ".com" ".bat" "") '("")))
                  (let ((candidate (concatenate 'string directory (if windows "\\" "/") program suffix)))
                    (when (eq (car (%file-status candidate)) :file) (return-from %search-path candidate))))
                (when (>= end (length path)) (return program))
                (setq start (+ end 1)))))))

(defun %spawn (program arguments &key input output error (environment (%environment)))
  "Runs PROGRAM with ARGUMENTS, strings, with the descriptors INPUT, OUTPUT and
ERROR as its standard streams (NIL shares the stream of this process), and the
ENVIRONMENT, a list of strings NAME=VALUE; returns the identifier of the
process."
  (%check-system-result
   (%os-spawn (%string-octets (%search-path program))
              (coerce (mapcar #'%string-octets (cons program arguments)) 'vector)
              (coerce (mapcar #'%string-octets environment) 'vector)
              (or input -1) (or output -1) (or error -1))
   (format nil "Running ~S" program)))

(defun %wait-process (pid)
  "Waits for the process PID to end; returns its exit status."
  (%check-system-result (%os-wait-process pid) "Waiting for a process"))

(defun %poll-process (pid)
  "The exit status of the process PID if it has ended, and otherwise NIL, at
once, without waiting."
  (let ((result (%os-poll-process pid)))
    (if (= result -11)
        nil
        (%check-system-result result "Polling a process"))))

(defun %kill-process (pid signal)
  "Sends the signal SIGNAL, a number, to the process PID; on Windows, ends it
with the exit code 128 plus SIGNAL."
  (%check-system-result (%os-kill-process pid signal) "Killing a process"))

(defun %exit (status) (%halt status))

;;; Sockets: IPv4. An address is a list of four octets.

(defun %address-octets (address) (%list-to-octets address))

(defun %socket-connect (address port)
  "A descriptor of a TCP connection to ADDRESS at PORT."
  (%check-system-result (%os-socket-connect (%address-octets address) port)
                        (format nil "Connecting to ~{~D~^.~}:~D" address port)))

(defun %socket-listen (address port &optional (backlog 16))
  "A descriptor of a TCP socket listening at ADDRESS and PORT."
  (%check-system-result (%os-socket-listen (%address-octets address) port backlog)
                        (format nil "Listening at ~{~D~^.~}:~D" address port)))

(defun %socket-accept (socket) (%check-system-result (%os-socket-accept socket) "Accepting a connection"))
(defun %socket-local-port (socket) (%check-system-result (%os-socket-local-port socket) "Reading a port"))

;;; Names of hosts: dotted addresses, localhost, the hosts file of the host,
;;; then a query over UDP to its first name server.

(defun %parse-dotted-address (string)
  (let ((parts nil) (start 0))
    (loop (let* ((end (or (position #\. string :start start) (length string)))
                 (part (parse-integer string :start start :end end :junk-allowed t)))
            (unless (and part (<= 0 part 255)) (return-from %parse-dotted-address nil))
            (push part parts)
            (when (>= end (length string)) (return))
            (setq start (+ end 1))))
    (if (= (length parts) 4) (nreverse parts) nil)))

(defun %file-lines (path)
  (let ((text (%octets-string (%read-whole-file path))) (lines nil) (start 0))
    (loop (let ((end (or (position #\Newline text :start start) (length text))))
            (push (subseq text start end) lines)
            (when (>= end (length text)) (return (nreverse lines)))
            (setq start (+ end 1))))))

(defun %split-fields (line)
  (let ((fields nil) (start nil))
    (dotimes (i (length line))
      (let ((blank (member (char line i) (list #\Space #\Tab))))
        (cond ((and blank start) (push (subseq line start i) fields) (setq start nil))
              ((and (not blank) (not start)) (setq start i)))))
    (when start (push (subseq line start) fields))
    (nreverse fields)))

(defun %resolve-host (name)
  "The IPv4 address of the host NAME, as a list of four octets."
  (or (%parse-dotted-address name)
      (and (string-equal name "localhost") (list 127 0 0 1))
      (ignore-errors
       (dolist (line (%file-lines (%hosts-file)) nil)
         (let ((fields (%split-fields (subseq line 0 (or (position #\# line) (length line))))))
           (when (and fields (member name (cdr fields) :test #'string-equal))
             (let ((address (%parse-dotted-address (car fields))))
               (when address (return address)))))))
      (%dns-query name)
      (error "Cannot resolve the host name" name)))

(defun %hosts-file ()
  "The path of the hosts file: /etc/hosts on Linux, and on Windows the file in
the directory of the system."
  (if (%host-windows-p)
      (concatenate 'string (substitute #\/ #\\ (or (%getenv "SystemRoot") "C:/Windows"))
                   "/System32/drivers/etc/hosts")
      "/etc/hosts"))

(defun %name-server ()
  "The address of the first name server of the host, or NIL: on Linux from
/etc/resolv.conf, and on Windows as the host reports it."
  (if (%host-windows-p)
      (let* ((buffer (%make-octet-buffer 64))
             (length (%os-name-server 0 buffer)))
        (and (< 0 length 64) (%parse-dotted-address (%octets-string buffer 0 length))))
      (ignore-errors
       (dolist (line (%file-lines "/etc/resolv.conf") nil)
         (let ((fields (%split-fields line)))
           (when (and (equal (car fields) "nameserver") (%parse-dotted-address (cadr fields)))
             (return (%parse-dotted-address (cadr fields)))))))))

(defun %dns-query (name)
  "The first IPv4 address of NAME from the first name server, or NIL."
  (let ((server (%name-server)))
    (when server
      (let ((query (%dns-question name))
            (socket (%check-system-result (%os-udp-socket) "Making a UDP socket"))
            (answer (%make-octet-buffer 512)))
        (unwind-protect
             (progn
               (%os-send-to socket query (%address-octets server) 53)
               (let ((count (%os-receive socket answer)))
                 (and (> count 12) (%dns-first-address answer count))))
          (%close-file-descriptor socket))))))

(defun %dns-question (name)
  ;; Identifier 4660, recursion desired, one question.
  (let ((octets (list 18 52 1 0 0 1 0 0 0 0 0 0)))
    (let ((start 0))
      (loop (let ((end (or (position #\. name :start start) (length name))))
              (setq octets (append octets (list (- end start))
                                   (map 'list #'char-code (subseq name start end))))
              (when (>= end (length name)) (return))
              (setq start (+ end 1)))))
    ;; The end of the name, type A and class IN.
    (%list-to-octets (append octets (list 0 0 1 0 1)))))

(defun %dns-first-address (answer count)
  (let ((questions (logior (ash (aref answer 4) 8) (aref answer 5)))
        (answers (logior (ash (aref answer 6) 8) (aref answer 7)))
        (offset 12))
    (dotimes (i questions) (setq offset (+ (%dns-skip-name answer offset) 4)))
    (dotimes (i answers nil)
      (setq offset (%dns-skip-name answer offset))
      (let ((type (logior (ash (aref answer offset) 8) (aref answer (+ offset 1))))
            (length (logior (ash (aref answer (+ offset 8)) 8) (aref answer (+ offset 9)))))
        (when (and (= type 1) (= length 4) (<= (+ offset 14) count))
          (return (list (aref answer (+ offset 10)) (aref answer (+ offset 11))
                        (aref answer (+ offset 12)) (aref answer (+ offset 13)))))
        (setq offset (+ offset 10 length))))))

(defun %dns-skip-name (answer offset)
  (loop (let ((length (aref answer offset)))
          (cond ((= length 0) (return (+ offset 1)))
                ((>= length 192) (return (+ offset 2)))
                (t (setq offset (+ offset 1 length)))))))
