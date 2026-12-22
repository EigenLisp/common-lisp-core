;;;; 11-system.lisp
;;;; The interface to the operating system: Linux on x86-64.
;;;;
;;;; Copyright (c) 2026 The EigenLisp Contributors. MIT License.
;;;;
;;;; Every call of the operating system goes through the VLM instruction
;;;; SYSTEM-CALL. The numbers of the calls and the layouts of their structures
;;;; are those of Linux on x86-64. A call that fails returns a negated error
;;;; number, which %CHECK-SYSTEM-CALL signals as an error.

(defconstant +sys-read+ 0)
(defconstant +sys-write+ 1)
(defconstant +sys-open+ 2)
(defconstant +sys-close+ 3)
(defconstant +sys-stat+ 4)
(defconstant +sys-lseek+ 8)
(defconstant +sys-pipe2+ 293)
(defconstant +sys-nanosleep+ 35)
(defconstant +sys-dup2+ 33)
(defconstant +sys-getpid+ 39)
(defconstant +sys-socket+ 41)
(defconstant +sys-connect+ 42)
(defconstant +sys-accept+ 43)
(defconstant +sys-sendto+ 44)
(defconstant +sys-recvfrom+ 45)
(defconstant +sys-shutdown+ 48)
(defconstant +sys-bind+ 49)
(defconstant +sys-listen+ 50)
(defconstant +sys-setsockopt+ 54)
(defconstant +sys-fork+ 57)
(defconstant +sys-execve+ 59)
(defconstant +sys-exit+ 60)
(defconstant +sys-wait4+ 61)
(defconstant +sys-kill+ 62)
(defconstant +sys-getcwd+ 79)
(defconstant +sys-chdir+ 80)
(defconstant +sys-rename+ 82)
(defconstant +sys-mkdir+ 83)
(defconstant +sys-rmdir+ 84)
(defconstant +sys-unlink+ 87)
(defconstant +sys-getdents64+ 217)
(defconstant +sys-clock-gettime+ 228)

(defconstant +o-rdonly+ 0)
(defconstant +o-wronly+ 1)
(defconstant +o-rdwr+ 2)
(defconstant +o-creat+ 64)
(defconstant +o-excl+ 128)
(defconstant +o-trunc+ 512)
(defconstant +o-append+ 1024)
(defconstant +o-directory+ 65536)
(defconstant +o-cloexec+ 524288)

(defun %system-call (number &rest arguments)
  "Calls the operating system with NUMBER and up to six ARGUMENTS; returns its
result, negative on failure."
  (destructuring-bind (&optional (a 0) (b 0) (c 0) (d 0) (e 0) (f 0)) arguments
    (case (length arguments)
      ((0) (%system-call-0 number))
      ((1) (%system-call-1 number a))
      ((2) (%system-call-2 number a b))
      ((3) (%system-call-3 number a b c))
      ((4) (%system-call-4 number a b c d))
      ((5) (%system-call-5 number a b c d e))
      (t (%system-call-6 number a b c d e f)))))

(defvar *errno-names*
  '((1 . "Operation not permitted") (2 . "No such file or directory") (3 . "No such process")
    (4 . "Interrupted system call") (5 . "Input/output error") (9 . "Bad file descriptor")
    (10 . "No child processes") (11 . "Resource temporarily unavailable") (12 . "Cannot allocate memory")
    (13 . "Permission denied") (17 . "File exists") (20 . "Not a directory") (21 . "Is a directory")
    (22 . "Invalid argument") (24 . "Too many open files") (28 . "No space left on device")
    (32 . "Broken pipe") (39 . "Directory not empty") (98 . "Address already in use")
    (104 . "Connection reset by peer") (110 . "Connection timed out") (111 . "Connection refused")
    (113 . "No route to host"))
  "Messages of the error numbers of Linux.")

(define-condition system-call-error (error)
  ((call :initarg :call :reader system-call-error-call)
   (errno :initarg :errno :reader system-call-error-errno))
  (:report (lambda (condition stream)
             (format stream "~A failed: ~A (error ~D)." (system-call-error-call condition)
                     (or (cdr (assoc (system-call-error-errno condition) *errno-names*)) "unknown error")
                     (system-call-error-errno condition)))))

(defun %check-system-call (result call)
  "RESULT, unless it is negative, when an error is signaled for CALL."
  (if (minusp result)
      (error 'system-call-error :call call :errno (- result))
      result))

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

(defun %open-file-descriptor (path flags &optional (mode 420))
  (%check-system-call (%system-call +sys-open+ (%string-octets path) (logior flags +o-cloexec+) mode)
                      (format nil "open(~S)" path)))
(defun %close-file-descriptor (descriptor) (%system-call +sys-close+ descriptor))

(defun %read-into (descriptor buffer start count)
  "Reads at most COUNT octets from DESCRIPTOR into BUFFER at START; returns the
number read, 0 at the end of the file."
  (if (= start 0)
      (%check-system-call (%system-call +sys-read+ descriptor buffer count) "read")
      (let* ((temporary (%make-octet-buffer count))
             (read (%check-system-call (%system-call +sys-read+ descriptor temporary count) "read")))
        (replace buffer temporary :start1 start :end2 read)
        read)))

(defun %write-all (descriptor octets)
  "Writes all of OCTETS to DESCRIPTOR."
  (let ((start 0) (length (length octets)))
    (loop (when (>= start length) (return length))
          (let ((written (%check-system-call
                          (%system-call +sys-write+ descriptor
                                        (if (= start 0) octets (subseq octets start)) (- length start))
                          "write")))
            (setq start (+ start written))))))

(defun %file-position-of (descriptor &optional position)
  (%system-call +sys-lseek+ descriptor (or position 0) (if position 0 1)))

;;; The status of a file: a list (KIND SIZE MODIFIED), KIND being :FILE,
;;; :DIRECTORY or :OTHER; NIL when there is no such file.
(defun %file-status (path)
  (let* ((buffer (%make-octet-buffer 144))
         (result (%system-call +sys-stat+ (%string-octets path) buffer)))
    (if (minusp result)
        nil
        (let ((mode (%octets-ref buffer 24 4)))
          (list (case (logand mode 61440) ((32768) :file) ((16384) :directory) (t :other))
                (%octets-ref buffer 48 8)
                (%octets-ref buffer 88 8))))))

(defun %current-directory ()
  (let* ((buffer (%make-octet-buffer 4096))
         (length (%check-system-call (%system-call +sys-getcwd+ buffer 4096) "getcwd")))
    (%octets-string buffer 0 (- length 1))))

(defun %directory-entries (path)
  "The names of the entries of the directory PATH, without . and .."
  (let ((descriptor (%open-file-descriptor path (logior +o-rdonly+ +o-directory+)))
        (buffer (%make-octet-buffer 8192))
        (names nil))
    (unwind-protect
         (loop (let ((count (%check-system-call (%system-call +sys-getdents64+ descriptor buffer 8192)
                                                "getdents64")))
                 (when (= count 0) (return))
                 (let ((offset 0))
                   (loop (when (>= offset count) (return))
                         (let* ((length (%octets-ref buffer (+ offset 16) 2))
                                (name-end (do ((j (+ offset 19) (+ j 1))) ((= (aref buffer j) 0) j)))
                                (name (%octets-string buffer (+ offset 19) name-end)))
                           (unless (member name '("." "..") :test #'string=) (push name names))
                           (setq offset (+ offset length)))))))
      (%close-file-descriptor descriptor))
    (nreverse names)))

(defun %delete-file (path) (%check-system-call (%system-call +sys-unlink+ (%string-octets path)) "unlink"))
(defun %rename-file (from to)
  (%check-system-call (%system-call +sys-rename+ (%string-octets from) (%string-octets to)) "rename"))
(defun %make-directory (path)
  (let ((result (%system-call +sys-mkdir+ (%string-octets path) 493)))
    (unless (= result -17) (%check-system-call result "mkdir"))))
(defun %change-directory (path) (%check-system-call (%system-call +sys-chdir+ (%string-octets path)) "chdir"))

;;; Time

(defun %clock (clock)
  "The time of CLOCK, 0 for real time or 1 for monotonic time, in
nanoseconds."
  (let ((buffer (%make-octet-buffer 16)))
    (%check-system-call (%system-call +sys-clock-gettime+ clock buffer) "clock_gettime")
    (+ (* (%octets-ref buffer 0 8) 1000000000) (%octets-ref buffer 8 8))))

(defconstant internal-time-units-per-second 1000000)
(defun get-internal-real-time () (floor (%clock 1) 1000))
(defun get-internal-run-time () (floor (%clock 1) 1000))
;;; Universal time counts seconds from 1900; Unix time from 1970.
(defun get-universal-time () (+ (floor (%clock 0) 1000000000) 2208988800))

(defun sleep (seconds)
  (let* ((nanoseconds (round (* seconds 1000000000)))
         (buffer (%make-octet-buffer 16)))
    (%octets-set buffer 0 8 (floor nanoseconds 1000000000))
    (%octets-set buffer 8 8 (mod nanoseconds 1000000000))
    (%system-call +sys-nanosleep+ buffer 0)
    nil))

;;; The environment of the process

(defun %read-whole-file (path)
  "The octets of the file PATH, read to its end."
  (let ((descriptor (%open-file-descriptor path +o-rdonly+))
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

(defun %split-octets (octets)
  "The strings of OCTETS separated by zero octets."
  (let ((strings nil) (start 0))
    (dotimes (i (length octets))
      (when (= (aref octets i) 0)
        (push (%octets-string octets start i) strings)
        (setq start (+ i 1))))
    (nreverse strings)))

(defun %command-line () (%split-octets (%read-whole-file "/proc/self/cmdline")))
(defun %environment () (%split-octets (%read-whole-file "/proc/self/environ")))
(defun %getenv (name)
  (let ((prefix (concatenate 'string name "=")))
    (dolist (entry (%environment) nil)
      (when (and (>= (length entry) (length prefix)) (string= prefix entry :end2 (length prefix)))
        (return (subseq entry (length prefix)))))))

;;; Processes

(defun %pipe ()
  "Makes a pipe; returns its descriptors for reading and for writing."
  (let ((buffer (%make-octet-buffer 8)))
    (%check-system-call (%system-call +sys-pipe2+ buffer +o-cloexec+) "pipe2")
    (values (%octets-ref buffer 0 4) (%octets-ref buffer 4 4))))

(defun %search-path (program)
  "The path of the executable PROGRAM: PROGRAM itself when it has a slash,
otherwise the first match in the directories of PATH."
  (if (find #\/ program)
      program
      (let ((path (or (%getenv "PATH") "/usr/bin:/bin")) (start 0))
        (loop (let* ((end (or (position #\: path :start start) (length path)))
                     (candidate (concatenate 'string (subseq path start end) "/" program)))
                (when (eq (car (%file-status candidate)) :file) (return candidate))
                (when (>= end (length path)) (return program))
                (setq start (+ end 1)))))))

(defun %spawn (program arguments &key input output error)
  "Runs PROGRAM with ARGUMENTS, strings, with the descriptors INPUT, OUTPUT and
ERROR as its standard streams (NIL leaves the stream of this process); returns
the identifier of the process."
  (let* ((path (%search-path program))
         (argv (coerce (mapcar #'%string-octets (cons program arguments)) 'vector))
         (envp (coerce (mapcar #'%string-octets (%environment)) 'vector))
         (path-octets (%string-octets path))
         (pid (%check-system-call (%system-call +sys-fork+) "fork")))
    (if (= pid 0)
        ;; In the child, a copy of this process until the program replaces it.
        (progn
          (when input (%system-call +sys-dup2+ input 0))
          (when output (%system-call +sys-dup2+ output 1))
          (when error (%system-call +sys-dup2+ error 2))
          (%system-call +sys-execve+ path-octets argv envp)
          (%system-call +sys-exit+ 127))
        pid)))

(defun %wait-process (pid)
  "Waits for the process PID to end; returns its exit status, or 128 plus the
number of the signal that ended it."
  (let ((buffer (%make-octet-buffer 4)))
    (%check-system-call (%system-call +sys-wait4+ pid buffer 0 0) "wait4")
    (let ((status (%octets-ref buffer 0 4)))
      (if (= (logand status 127) 0)
          (logand (ash status -8) 255)
          (+ 128 (logand status 127))))))

(defun %exit (status) (%system-call +sys-exit+ status))

;;; Sockets: IPv4 TCP.

(defconstant +af-inet+ 2)
(defconstant +sock-stream+ 1)
(defconstant +sock-dgram+ 2)

(defun %socket-address (address port)
  "A struct sockaddr_in for ADDRESS, a list of four octets, and PORT."
  (let ((buffer (%make-octet-buffer 16)))
    (%octets-set buffer 0 2 +af-inet+)
    (setf (aref buffer 2) (ash port -8))
    (setf (aref buffer 3) (logand port 255))
    (dotimes (i 4) (setf (aref buffer (+ 4 i)) (nth i address)))
    buffer))

(defun %make-socket (&optional (type +sock-stream+))
  (%check-system-call (%system-call +sys-socket+ +af-inet+ (logior type +o-cloexec+) 0) "socket"))

(defun %socket-connect (address port)
  "A descriptor of a TCP connection to ADDRESS, a list of four octets, at PORT."
  (let ((socket (%make-socket)))
    (let ((result (%system-call +sys-connect+ socket (%socket-address address port) 16)))
      (when (minusp result)
        (%close-file-descriptor socket)
        (%check-system-call result (format nil "connect to ~{~D~^.~}:~D" address port))))
    socket))

(defun %socket-listen (address port &optional (backlog 16))
  "A descriptor of a TCP socket listening at ADDRESS and PORT."
  (let ((socket (%make-socket))
        (one (%make-octet-buffer 4)))
    (%octets-set one 0 4 1)
    ;; SOL_SOCKET and SO_REUSEADDR.
    (%system-call +sys-setsockopt+ socket 1 2 one 4)
    (%check-system-call (%system-call +sys-bind+ socket (%socket-address address port) 16) "bind")
    (%check-system-call (%system-call +sys-listen+ socket backlog) "listen")
    socket))

(defun %socket-accept (socket)
  (%check-system-call (%system-call +sys-accept+ socket 0 0) "accept"))

(defun %socket-local-port (socket)
  "The port to which SOCKET is bound."
  (let ((buffer (%make-octet-buffer 16)) (length (%make-octet-buffer 4)))
    (%octets-set length 0 4 16)
    ;; getsockname is call 51.
    (%check-system-call (%system-call 51 socket buffer length) "getsockname")
    (logior (ash (aref buffer 2) 8) (aref buffer 3))))

;;; Names of hosts: dotted addresses, localhost, /etc/hosts, then the first
;;; name server of /etc/resolv.conf over UDP.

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
       (dolist (line (%file-lines "/etc/hosts") nil)
         (let ((fields (%split-fields (subseq line 0 (or (position #\# line) (length line))))))
           (when (and fields (member name (cdr fields) :test #'string-equal))
             (let ((address (%parse-dotted-address (car fields))))
               (when address (return address)))))))
      (%dns-query name)
      (error "Cannot resolve the host name" name)))

(defun %dns-query (name)
  "The first IPv4 address of NAME from the first name server, or NIL."
  (let ((server (ignore-errors
                 (dolist (line (%file-lines "/etc/resolv.conf") nil)
                   (let ((fields (%split-fields line)))
                     (when (and (equal (car fields) "nameserver") (%parse-dotted-address (cadr fields)))
                       (return (%parse-dotted-address (cadr fields)))))))))
    (when server
      (let ((query (%dns-question name))
            (socket (%make-socket +sock-dgram+))
            (answer (%make-octet-buffer 512)))
        (unwind-protect
             (progn
               (%system-call +sys-sendto+ socket query (length query) 0 (%socket-address server 53) 16)
               (let ((count (%system-call +sys-recvfrom+ socket answer 512 0 0 0)))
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
