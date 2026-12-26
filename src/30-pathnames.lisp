;;;; 30-pathnames.lisp
;;;; Logical pathnames (CLHS 19.3), and the matching and translation of
;;;; wildcards (PATHNAME-MATCH-P, TRANSLATE-PATHNAME).
;;;;
;;;; Copyright (c) 2026 The EigenLisp Contributors. MIT License.
;;;;
;;;; A logical pathname is a pathname of 13-files.lisp whose host is the name
;;;; of a logical host, an upper-case string; the hosts and their translations
;;;; are kept in *%LOGICAL-HOSTS*. Its components are upper-case strings and
;;;; wildcards. In a component, * matches any characters (a component of * alone
;;;; is :WILD), and in a directory ** matches any number of components
;;;; (:WILD-INFERIORS). A logical pathname translated to a physical pathname has
;;;; its components in lower case.

(defvar *%logical-hosts* (make-hash-table :test 'equal)
  "The logical hosts, by name, and their translations: lists of a logical
wildcard pathname and the pathname it translates to.")

(defun %logical-host-p (host)
  (and (stringp host) (nth-value 1 (gethash (string-upcase host) *%logical-hosts*))))

(defun %logical-pathname-p (object)
  (and (pathnamep object) (stringp (%structure-ref object 0))))

;;; Parsing

(defun %logical-word (string)
  "The component of the logical pathname word STRING: :WILD for *,
:WILD-INFERIORS for **, otherwise STRING in upper case."
  (cond ((string= string "*") :wild)
        ((string= string "**") :wild-inferiors)
        (t (string-upcase string))))

(defun %parse-logical-namestring (string host)
  "The logical pathname of STRING, on HOST unless STRING names its own."
  (let* ((colon (position #\: string))
         (host (string-upcase (if colon (subseq string 0 colon) host)))
         (rest (if colon (subseq string (+ colon 1)) string))
         (relative (and (> (length rest) 0) (char= (char rest 0) #\;)))
         (parts nil) (start (if relative 1 0)))
    (loop (let ((semicolon (position #\; rest :start start)))
            (unless semicolon (return))
            (push (%logical-word (subseq rest start semicolon)) parts)
            (setq start (+ semicolon 1))))
    (let* ((file (subseq rest start))
           (first-dot (position #\. file))
           (second-dot (and first-dot (position #\. file :start (+ first-dot 1))))
           (name (subseq file 0 (or first-dot (length file))))
           (type (and first-dot (subseq file (+ first-dot 1) (or second-dot (length file)))))
           (version (and second-dot (subseq file (+ second-dot 1)))))
      (%make-pathname-object host :unspecific
                             (cons (if relative :relative :absolute) (nreverse parts))
                             (if (string= name "") nil (%logical-word name))
                             (and type (%logical-word type))
                             (cond ((null version) nil)
                                   ((string-equal version "NEWEST") :newest)
                                   ((string= version "*") :wild)
                                   (t (parse-integer version)))))))

(defvar *%parse-physical-namestring* #'parse-namestring
  "The PARSE-NAMESTRING of 13-files.lisp, which parses physical namestrings.")

(defun %logical-namestring-host (string)
  "The logical host that STRING names before its first colon, or NIL."
  (let ((colon (position #\: string)))
    (and colon (> colon 0) (%logical-host-p (subseq string 0 colon)) (subseq string 0 colon))))

(defun parse-namestring (thing &optional host default-pathname &key (start 0) end junk-allowed)
  "The pathname that THING denotes, and the index after it: a logical pathname
when HOST, or the host that THING names, is a logical host."
  (declare (ignore default-pathname junk-allowed))
  (if (stringp thing)
      (let* ((string (subseq thing start end))
             (named (%logical-namestring-host string)))
        (cond ((or named (%logical-host-p host))
               (let ((pathname (%parse-logical-namestring string host)))
                 (when (and host named (string-not-equal host named))
                   (error "The namestring ~S names the host ~S, not ~S." string named host))
                 (values pathname (or end (length thing)))))
              (t (funcall *%parse-physical-namestring* thing host nil :start start :end end))))
      (funcall *%parse-physical-namestring* thing host nil :start start :end end)))

(defun logical-pathname (pathspec)
  "The logical pathname that PATHSPEC, a logical pathname, a namestring of one
or a stream, denotes."
  (let ((pathname (if (stringp pathspec)
                      (let ((host (%logical-namestring-host pathspec)))
                        (unless host
                          (error 'type-error :datum pathspec :expected-type 'logical-pathname))
                        (%parse-logical-namestring pathspec host))
                      (pathname pathspec))))
    (unless (%logical-pathname-p pathname)
      (error 'type-error :datum pathspec :expected-type 'logical-pathname))
    pathname))

;;; Namestrings

(defun %logical-component (component)
  (case component ((:wild) "*") ((:wild-inferiors) "**") (t component)))

(defun %logical-directory-namestring (pathname)
  (let ((directory (pathname-directory pathname)))
    (with-output-to-string (s)
      (when (eq (car directory) :relative) (write-char #\; s))
      (dolist (part (cdr directory)) (write-string (%logical-component part) s) (write-char #\; s)))))

(defun %logical-file-namestring (pathname)
  (with-output-to-string (s)
    (when (pathname-name pathname) (write-string (%logical-component (pathname-name pathname)) s))
    (when (pathname-type pathname)
      (write-char #\. s)
      (write-string (%logical-component (pathname-type pathname)) s)
      (let ((version (pathname-version pathname)))
        (when version
          (write-char #\. s)
          (cond ((eq version :wild) (write-char #\* s))
                ((eq version :newest) (write-string "NEWEST" s))
                (t (princ version s))))))))

(defvar *%physical-namestring* #'namestring)
(defvar *%physical-directory-namestring* #'directory-namestring)
(defvar *%physical-file-namestring* #'file-namestring)

(defun namestring (pathname)
  "The namestring of PATHNAME."
  (let ((pathname (pathname pathname)))
    (if (%logical-pathname-p pathname)
        (concatenate 'string (pathname-host pathname) ":" (%logical-directory-namestring pathname)
                     (%logical-file-namestring pathname))
        (funcall *%physical-namestring* pathname))))

(defun directory-namestring (pathname)
  "The namestring of the directory of PATHNAME."
  (let ((pathname (pathname pathname)))
    (if (%logical-pathname-p pathname)
        (%logical-directory-namestring pathname)
        (funcall *%physical-directory-namestring* pathname))))

(defun file-namestring (pathname)
  "The namestring of the name, type and version of PATHNAME."
  (let ((pathname (pathname pathname)))
    (if (%logical-pathname-p pathname)
        (%logical-file-namestring pathname)
        (funcall *%physical-file-namestring* pathname))))

(defun host-namestring (pathname)
  "The namestring of the host of PATHNAME: its logical host, or empty."
  (let ((pathname (pathname pathname)))
    (if (%logical-pathname-p pathname) (pathname-host pathname) "")))

;;; Matching wildcards. A match of a component returns its captures: the
;;; strings that its wildcards matched, and for :WILD-INFERIORS the list of
;;; the components it matched.

(defun %match-string (pattern string)
  "Whether STRING matches PATTERN, a string with * wildcards; and the strings
that the wildcards matched."
  (labels ((walk (p s)
             (cond ((= p (length pattern)) (if (= s (length string)) (values t nil) nil))
                   ((char= (char pattern p) #\*)
                    (loop for end from (length string) downto s
                          do (multiple-value-bind (matched captures) (walk (+ p 1) end)
                               (when matched (return (values t (cons (subseq string s end) captures)))))
                          finally (return nil)))
                   ((and (< s (length string)) (char-equal (char pattern p) (char string s)))
                    (walk (+ p 1) (+ s 1)))
                   (t nil))))
    (walk 0 0)))

(defun %match-component (pattern value)
  "Whether VALUE matches the component PATTERN, and the captures."
  (cond ((or (null pattern) (eq pattern :wild)) (values t (list value)))
        ((and (stringp pattern) (stringp value) (find #\* pattern)) (%match-string pattern value))
        ((and (stringp pattern) (stringp value)) (values (string-equal pattern value) nil))
        (t (values (eql pattern value) nil))))

(defun %match-directory (pattern directory)
  "Whether DIRECTORY matches the directory PATTERN, and the captures."
  (cond ((null pattern) (values t (list (cdr directory))))
        ((null directory) (values (equal pattern '(:absolute :wild-inferiors)) nil))
        ((not (eq (car pattern) (car directory))) nil)
        (t (labels ((walk (ps ds)
                      (cond ((null ps) (if (null ds) (values t nil) nil))
                            ((eq (car ps) :wild-inferiors)
                             (loop for count from (length ds) downto 0
                                   do (multiple-value-bind (matched captures) (walk (cdr ps) (nthcdr count ds))
                                        (when matched
                                          (return (values t (cons (subseq ds 0 count) captures)))))
                                   finally (return nil)))
                            ((null ds) nil)
                            (t (multiple-value-bind (matched captures) (%match-component (car ps) (car ds))
                                 (when matched
                                   (multiple-value-bind (rest-matched rest-captures) (walk (cdr ps) (cdr ds))
                                     (when rest-matched (values t (append captures rest-captures))))))))))
             (walk (cdr pattern) (cdr directory))))))

(defun %pathname-match (pathname wildcard)
  "Whether PATHNAME matches WILDCARD; and the captures of its directory, name,
type and version."
  (multiple-value-bind (directory-p directory) (%match-directory (pathname-directory wildcard)
                                                                 (pathname-directory pathname))
    (multiple-value-bind (name-p name) (%match-component (pathname-name wildcard) (pathname-name pathname))
      (multiple-value-bind (type-p type) (%match-component (pathname-type wildcard) (pathname-type pathname))
        (let ((version-p (or (member (pathname-version wildcard) '(nil :wild :newest))
                             (eql (pathname-version wildcard) (pathname-version pathname)))))
          (if (and directory-p name-p type-p version-p)
              (values t (list directory name type))
              nil))))))

(defun pathname-match-p (pathname wildcard)
  "Whether PATHNAME matches WILDCARD, whose missing components match any."
  (and (%pathname-match (pathname pathname) (pathname wildcard)) t))

(defun wild-pathname-p (pathname &optional field)
  "Whether PATHNAME, or its component FIELD, has a wildcard."
  (let ((pathname (pathname pathname)))
    (flet ((wild (x) (or (member x '(:wild :wild-inferiors)) (and (stringp x) (find #\* x)))))
      (and (case field
             ((:host) nil)
             ((:device) nil)
             ((:name) (wild (pathname-name pathname)))
             ((:type) (wild (pathname-type pathname)))
             ((:version) (wild (pathname-version pathname)))
             ((:directory) (some #'wild (cdr (pathname-directory pathname))))
             ((nil) (or (wild (pathname-name pathname)) (wild (pathname-type pathname))
                        (wild (pathname-version pathname))
                        (some #'wild (cdr (pathname-directory pathname)))))
             (t (error 'type-error :datum field
                                   :expected-type '(member nil :host :device :directory :name :type :version))))
           t))))

;;; Translating wildcards (CLHS 19.2.2.3): each wildcard of TO-WILDCARD takes,
;;; in order, what the wildcards of FROM-WILDCARD matched in the same
;;; component.

(defun %fill-string (pattern captures)
  "PATTERN with each * replaced by the next of CAPTURES."
  (with-output-to-string (s)
    (dotimes (i (length pattern))
      (if (char= (char pattern i) #\*)
          (let ((capture (pop captures))) (when capture (write-string capture s)))
          (write-char (char pattern i) s)))))

(defun %translate-component (pattern captures source)
  (cond ((or (null pattern) (eq pattern :wild))
         (if (and captures (stringp (car captures))) (car captures) source))
        ((and (stringp pattern) (find #\* pattern))
         (%fill-string pattern (remove-if-not #'stringp captures)))
        (t pattern)))

(defun %translate-directory (pattern captures source)
  (if (null pattern)
      source
      (cons (car pattern)
            (mapcan (lambda (part)
                      (cond ((eq part :wild-inferiors)
                             (let ((capture (pop captures))) (copy-list (if (listp capture) capture (list capture)))))
                            ((eq part :wild) (list (let ((capture (pop captures))) (if (listp capture) (car capture) capture))))
                            ((and (stringp part) (find #\* part))
                             (let ((strings nil))
                               (dotimes (i (count #\* part)) (push (pop captures) strings))
                               (list (%fill-string part (nreverse strings)))))
                            (t (list part))))
                    (cdr pattern)))))

(defun translate-pathname (source from-wildcard to-wildcard &key)
  "SOURCE, which matches FROM-WILDCARD, translated to the form of TO-WILDCARD."
  (let ((source (pathname source)) (from (pathname from-wildcard)) (to (pathname to-wildcard)))
    (multiple-value-bind (matched captures) (%pathname-match source from)
      (unless matched (error "~S does not match ~S." source from))
      (destructuring-bind (directory name type) captures
        (%make-pathname-object (pathname-host to)
                               (if (%logical-pathname-p to) :unspecific (pathname-device to))
                               (%translate-directory (pathname-directory to) directory (pathname-directory source))
                               (%translate-component (pathname-name to) name (pathname-name source))
                               (%translate-component (pathname-type to) type (pathname-type source))
                               (if (member (pathname-version to) '(nil :wild))
                                   (pathname-version source)
                                   (pathname-version to)))))))

;;; Translations of logical hosts

(defun logical-pathname-translations (host)
  "The translations of the logical host HOST."
  (multiple-value-bind (translations found) (gethash (string-upcase (string host)) *%logical-hosts*)
    (unless found (error 'type-error :datum host :expected-type 'logical-host))
    translations))

(defun (setf logical-pathname-translations) (translations host)
  "Defines the logical host HOST, or replaces its translations, with
TRANSLATIONS: a list of a logical wildcard namestring or pathname and the
pathname it translates to."
  (let ((host (string-upcase (string host))))
    (unless (nth-value 1 (gethash host *%logical-hosts*)) (setf (gethash host *%logical-hosts*) nil))
    (setf (gethash host *%logical-hosts*)
          (mapcar (lambda (translation)
                    (list (let ((from (first translation)))
                            (if (stringp from) (%parse-logical-namestring from host) from))
                          (pathname (second translation))))
                  translations))
    translations))

(defun load-logical-pathname-translations (host)
  "NIL when HOST is a defined logical host; otherwise an error, as Core has no
files of translations."
  (if (%logical-host-p host)
      nil
      (error "The logical host ~S is not defined, and Core has no files of translations." host)))

(defun %lower-case-components (pathname)
  "The physical PATHNAME with the components translated from a logical
pathname in lower case."
  (flet ((lower (x) (if (stringp x) (string-downcase x) x)))
    (%make-pathname-object (pathname-host pathname) (pathname-device pathname)
                           (let ((directory (pathname-directory pathname)))
                             (and directory (cons (car directory) (mapcar #'lower (cdr directory)))))
                           (lower (pathname-name pathname)) (lower (pathname-type pathname))
                           (if (integerp (pathname-version pathname)) :newest (pathname-version pathname)))))

(defun translate-logical-pathname (pathname &key)
  "The physical pathname of PATHNAME, by the first translation of its logical
host that it matches."
  (let ((pathname (pathname pathname)))
    (if (not (%logical-pathname-p pathname))
        pathname
        (let ((translation (find-if (lambda (translation) (pathname-match-p pathname (first translation)))
                                    (logical-pathname-translations (pathname-host pathname)))))
          (unless translation
            (error 'file-error :pathname pathname))
          (let ((result (translate-pathname pathname (first translation) (second translation))))
            (if (%logical-pathname-p result)
                (translate-logical-pathname result)
                (%lower-case-components result)))))))

(defun %native-namestring (pathname)
  "The namestring of the file of PATHNAME, merged and translated."
  (namestring (translate-logical-pathname (merge-pathnames pathname))))

;;; DIRECTORY of a logical pathname lists the files of its translation (CLHS
;;; 19.3.1).
(let ((physical (symbol-function 'directory)))
  (fset 'directory
        (lambda (pathspec &rest keys)
          (apply physical (translate-logical-pathname pathspec) keys))))
