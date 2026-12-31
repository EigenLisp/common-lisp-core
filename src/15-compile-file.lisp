;;;; 15-compile-file.lisp
;;;; COMPILE-FILE, and the loading of the files it writes (CLHS 3.2, 24.1).
;;;;
;;;; Copyright (c) 2026 The EigenLisp Contributors. MIT License.
;;;;
;;;; COMPILE-FILE processes the top-level forms of a file as CLHS 3.2.3.1
;;;; requires, compiles each into a code object of the VLM, and writes the code
;;;; objects, with the literal objects they refer to, into a binary file, a
;;;; FASL. LOAD recognizes a FASL by its first octets, rebuilds the objects and
;;;; calls the code of each top-level form in turn, without compiling.
;;;;
;;;; A FASL is the eight octets "EIGLFASL", its version, the key of the
;;;; instruction set of the VLM it was compiled for, and a sequence of
;;;; operations, each an octet followed by its operands. Integers are written
;;;; as unsigned LEB128 numbers, signed ones in zigzag form. The objects that
;;;; are read are numbered in the order of their creation; a later reference
;;;; to the same object is written by its number, which keeps the identity and
;;;; the circularity of literal objects within the file (CLHS 3.2.4.4).
;;;;
;;;; Literal objects are externalized by the rules of CLHS 3.2.4.2.2: numbers,
;;;; characters, strings, symbols by their names and the names of their home
;;;; packages, conses, vectors, packages and pathnames by their names, hash
;;;; tables by their tests and entries, classes by their names, and other
;;;; instances by the forms of MAKE-LOAD-FORM. The form of a LOAD-TIME-VALUE
;;;; is compiled and called when the file is loaded.

(defconstant +fasl-version+ 4 "The version of the format of FASL files.")
(defvar *fasl-type* "efasl"
  "The type of the pathnames of compiled files, which are in the EigenLisp FASL
format.")

;;; The operations of a FASL.
(defconstant +fasl-nil+ 0)
(defconstant +fasl-t+ 1)
(defconstant +fasl-fixnum+ 2)
(defconstant +fasl-bignum+ 3)
(defconstant +fasl-ratio+ 4)
(defconstant +fasl-double+ 5)
(defconstant +fasl-character+ 6)
(defconstant +fasl-string+ 7)
(defconstant +fasl-symbol+ 8)
(defconstant +fasl-cons+ 9)
(defconstant +fasl-vector+ 10)
(defconstant +fasl-octets+ 11)
(defconstant +fasl-code+ 12)
(defconstant +fasl-reference+ 13)
(defconstant +fasl-package+ 14)
(defconstant +fasl-pathname+ 15)
(defconstant +fasl-load-form+ 16)
(defconstant +fasl-hash-table+ 17)
(defconstant +fasl-load-time-value+ 18)
(defconstant +fasl-top-level+ 19)
(defconstant +fasl-end+ 20)
(defconstant +fasl-complex+ 21)
(defconstant +fasl-array+ 22)

(defvar *%fasl-key* nil "The key of the instruction set of the VLM, once computed.")

(defun %fasl-key ()
  "A 30-bit hash of the instruction set of the VLM: the names, opcodes and
operands of its instructions. A FASL is loaded only by a Core whose key is the
same."
  (or *%fasl-key*
      (let ((hash 2166136261))
        (labels ((mix (value) (setq hash (logand (* (logxor hash (logand value 1073741823)) 16777619)
                                                 1073741823)))
                 (mix-tree (tree)
                   (cond ((symbolp tree) (map nil (lambda (c) (mix (char-code c))) (symbol-name tree)))
                         ((integerp tree) (mix tree))
                         ((consp tree) (mix-tree (car tree)) (mix 40) (mix-tree (cdr tree))))))
          (mix-tree *vlm-instructions*))
        (setq *%fasl-key* hash))))

;;; Code objects

(defun %compile-to-code (form)
  "A code object of a function of no arguments that evaluates FORM."
  (%compile-record (cadr (convert-lambda (list 'lambda nil form) (null-environment) nil))))

(defun %code-p (object) (eql (%widetag-of object) 79))
(defun %code-constants (code) (%object-ref code 0))
(defun %code-length (code) (%object-ref code 1))
(defun %code-octets (code)
  "The instructions of CODE, as a vector of octets."
  (let ((octets (make-array (%code-length code) :element-type '(unsigned-byte 8))))
    (dotimes (index (%code-length code) octets)
      (setf (aref octets index) (%raw-ref8 code index)))))

;;; The placeholder of the value of a LOAD-TIME-VALUE form in a compiled file.
(defun %make-load-time-value (form)
  (let ((placeholder (%make-structure '%load-time-value 1)))
    (%structure-set placeholder 0 form)
    placeholder))
(defun %load-time-value-p (object) (eq (%structure-type object) '%load-time-value))

;;; MAKE-LOAD-FORM (CLHS, MAKE-LOAD-FORM)

(defgeneric make-load-form (object &optional environment))
(defmethod make-load-form ((object t) &optional environment)
  (error "The object ~S cannot be written to a compiled file." object))
(defmethod make-load-form ((object class) &optional environment)
  `(find-class ',(%class-name object)))

(defun make-load-form-saving-slots (object &key slot-names environment)
  "Forms that make an instance of the class of OBJECT and set its slots named
by SLOT-NAMES, by default all, to their values in OBJECT."
  (let* ((class (class-of object))
         (names (or slot-names (mapcar #'%slot-name (%class-slots class)))))
    (values `(allocate-instance (find-class ',(%class-name class)))
            `(progn ,@(mapcan (lambda (name)
                                (if (slot-boundp object name)
                                    (list `(setf (slot-value ',object ',name) ',(slot-value object name)))
                                    nil))
                              names)))))

;;; Writing

(defvar *%fasl-octets* nil "The octets written so far, most recent first.")
(defvar *%fasl-table* nil "The objects written, by EQ, to their numbers.")
(defvar *%fasl-count* 0 "The number of the next object.")
(defvar *%fasl-in-progress* nil "The objects whose creation forms are being written.")
(defvar *%fasl-deferred* nil
  "The objects and initialization forms whose initialization waits for the
outermost object being made, most recently made first, the order in which
they are run, as ansi-test expects.")

(defun %fasl-octet (octet) (push octet *%fasl-octets*))
(defun %fasl-unsigned (n)
  "Writes the non-negative integer N as an unsigned LEB128 number."
  (loop (let ((low (logand n 127)))
          (setq n (ash n -7))
          (if (zerop n)
              (return (%fasl-octet low))
              (%fasl-octet (logior low 128))))))
(defun %fasl-signed (n) (%fasl-unsigned (if (minusp n) (- (* -2 n) 1) (* 2 n))))
(defun %fasl-text (string)
  "Writes STRING as its length and the codes of its characters."
  (%fasl-unsigned (length string))
  (map nil (lambda (c) (%fasl-unsigned (char-code c))) string))

(defun %fasl-register (object)
  (setf (gethash object *%fasl-table*) *%fasl-count*)
  (setq *%fasl-count* (+ *%fasl-count* 1)))

(defun %fasl-write (object)
  "Writes OBJECT, or a reference to it when it has been written."
  (let ((number (gethash object *%fasl-table*)))
    (cond (number (%fasl-octet +fasl-reference+) (%fasl-unsigned number))
          ((null object) (%fasl-octet +fasl-nil+))
          ((eq object t) (%fasl-octet +fasl-t+))
          ((fixnump object) (%fasl-octet +fasl-fixnum+) (%fasl-signed object))
          ((bignump object)
           (%fasl-octet +fasl-bignum+)
           (%fasl-octet (if (minusp object) 1 0))
           (let ((digits (%integer-mag object)))
             (%fasl-unsigned (length digits))
             (dolist (digit digits) (%fasl-unsigned digit))))
          ((ratiop object)
           (%fasl-octet +fasl-ratio+)
           (%fasl-write (numerator object))
           (%fasl-write (denominator object)))
          ((complexp object)
           (%fasl-octet +fasl-complex+)
           (%fasl-write (realpart object))
           (%fasl-write (imagpart object)))
          ((double-float-p object)
           (%fasl-octet +fasl-double+)
           (%fasl-unsigned (%double-high-bits object))
           (%fasl-unsigned (%double-low-bits object)))
          ((characterp object) (%fasl-octet +fasl-character+) (%fasl-unsigned (char-code object)))
          ((and (arrayp object) (or (%array-header-p object) (simple-bit-vector-p object)))
           ;; An array other than a simple vector, string or vector of octets:
           ;; its element type, dimensions, fill pointer and adjustability,
           ;; then its elements in row-major order (CLHS 3.2.4.2.2).
           (%fasl-octet +fasl-array+)
           (%fasl-write (array-element-type object))
           (%fasl-write (array-dimensions object))
           (%fasl-write (and (array-has-fill-pointer-p object) (fill-pointer object)))
           (%fasl-write (adjustable-array-p object))
           (%fasl-register object)
           (dotimes (index (array-total-size object)) (%fasl-write (row-major-aref object index))))
          ((stringp object) (%fasl-register object) (%fasl-octet +fasl-string+) (%fasl-text object))
          ((symbolp object)
           (%fasl-register object)
           (%fasl-octet +fasl-symbol+)
           (let ((package (symbol-package object)))
             (if package
                 (progn (%fasl-octet 1) (%fasl-text (package-name package)))
                 (%fasl-octet 0)))
           (%fasl-text (symbol-name object)))
          ((consp object) (%fasl-write-list object))
          ((simple-vector-p object)
           (%fasl-register object)
           (%fasl-octet +fasl-vector+)
           (%fasl-unsigned (length object))
           (dotimes (index (length object)) (%fasl-write (svref object index))))
          ((%octet-vector-p object)
           (%fasl-register object)
           (%fasl-octet +fasl-octets+)
           (%fasl-unsigned (length object))
           (dotimes (index (length object)) (%fasl-octet (aref object index))))
          ((%code-p object)
           (%fasl-octet +fasl-code+)
           (let ((octets (%code-octets object)))
             (%fasl-unsigned (length octets))
             (dotimes (index (length octets)) (%fasl-octet (aref octets index))))
           (%fasl-write (%code-constants object))
           (%fasl-register object))
          ((packagep object) (%fasl-register object) (%fasl-octet +fasl-package+) (%fasl-text (package-name object)))
          ;; A pathname is written as its version and its namestring, which
          ;; does not give the version.
          ((pathnamep object)
           (%fasl-octet +fasl-pathname+)
           (%fasl-write (pathname-version object))
           (%fasl-register object)
           (%fasl-text (namestring object)))
          ((hash-table-p object)
           ;; The test is written first, since the table is made from it.
           (%fasl-octet +fasl-hash-table+)
           (%fasl-write (hash-table-test object))
           (%fasl-register object)
           (%fasl-unsigned (hash-table-count object))
           (maphash (lambda (key value) (%fasl-write key) (%fasl-write value)) object))
          ((%load-time-value-p object)
           (%fasl-octet +fasl-load-time-value+)
           (%fasl-write (%compile-to-code (%structure-ref object 0)))
           (%fasl-register object))
          ((or (%instance-p object) (%class-p object)) (%fasl-write-load-form object))
          (t (error "The object ~S cannot be written to a compiled file." object)))))

(defun %fasl-write-list (list)
  "Writes the conses of LIST in a chain, each followed by its car, then the
final cdr; a cons already written ends the chain with a reference."
  (loop (unless (and (consp list) (null (gethash list *%fasl-table*)))
          (return (%fasl-write list)))
        (%fasl-register list)
        (%fasl-octet +fasl-cons+)
        (%fasl-write (car list))
        (setq list (cdr list))))

(defun %form-refers-to-p (form objects)
  "Whether FORM, a tree of conses and simple vectors, contains one of OBJECTS."
  (cond ((member form objects :test #'eq) t)
        ((consp form) (or (%form-refers-to-p (car form) objects) (%form-refers-to-p (cdr form) objects)))
        ((simple-vector-p form) (some (lambda (element) (%form-refers-to-p element objects)) form))
        (t nil)))

(defun %fasl-write-load-form (object)
  "Writes OBJECT by the forms that MAKE-LOAD-FORM returns for it: the code of
its creation form, then that of its initialization form, which may refer to
OBJECT itself."
  (when (member object *%fasl-in-progress*)
    (error "The creation form of ~S refers to the object itself." object))
  (multiple-value-bind (creation initialization) (make-load-form object)
    (%fasl-octet +fasl-load-form+)
    (let ((*%fasl-in-progress* (cons object *%fasl-in-progress*)))
      (%fasl-write (%compile-to-code creation)))
    (%fasl-register object)
    ;; The initialization form is evaluated as soon as possible after the
    ;; creation form (CLHS 3.2.4.4): at once, unless it refers to an object
    ;; whose creation form is still being written; then after the outermost
    ;; of those objects is made.
    (cond ((and *%fasl-in-progress* initialization
                (%form-refers-to-p initialization *%fasl-in-progress*))
           (push (cons object initialization) *%fasl-deferred*)
           (%fasl-write nil)
           (%fasl-unsigned 0))
          (t
           (%fasl-write (if initialization (%compile-to-code initialization) nil))
           ;; The outermost object runs the deferred initialization forms.
           (let ((deferred (if *%fasl-in-progress* nil *%fasl-deferred*)))
             (unless *%fasl-in-progress* (setq *%fasl-deferred* nil))
             (%fasl-unsigned (length deferred))
             (dolist (entry deferred)
               (%fasl-write (%compile-to-code (cdr entry)))))))))

;;; Reading

(defvar *%fasl-input* nil "The octets of the FASL being loaded.")
(defvar *%fasl-position* 0 "The index of the next octet of the FASL.")
(defvar *%fasl-objects* nil "The objects read, a hash table from their numbers.")

(defun %fasl-read-octet ()
  (when (>= *%fasl-position* (length *%fasl-input*))
    (error "The compiled file ends early."))
  (prog1 (aref *%fasl-input* *%fasl-position*)
    (setq *%fasl-position* (+ *%fasl-position* 1))))
(defun %fasl-read-unsigned ()
  (let ((value 0) (shift 0))
    (loop (let ((octet (%fasl-read-octet)))
            (setq value (+ value (ash (logand octet 127) shift)))
            (setq shift (+ shift 7))
            (when (< octet 128) (return value))))))
(defun %fasl-read-signed ()
  (let ((n (%fasl-read-unsigned))) (if (oddp n) (- (ash (+ n 1) -1)) (ash n -1))))
(defun %fasl-read-text ()
  (let* ((length (%fasl-read-unsigned))
         (string (make-string length)))
    (dotimes (index length string)
      (setf (char string index) (code-char (%fasl-read-unsigned))))))

(defvar *%fasl-object-count* 0 "The number of the next object read.")

(defun %fasl-note (object)
  "Gives OBJECT the next number, and returns it."
  (setf (gethash *%fasl-object-count* *%fasl-objects*) object)
  (setq *%fasl-object-count* (+ *%fasl-object-count* 1))
  object)
(defun %fasl-object (number)
  (multiple-value-bind (object found) (gethash number *%fasl-objects*)
    (unless found (error "A compiled file refers to an object it has not made."))
    object))

(defun %fasl-read ()
  "Reads the next object of the FASL."
  (let ((operation (%fasl-read-octet)))
    (case operation
      ((0) nil)
      ((1) t)
      ((2) (%fasl-read-signed))
      ((3) (let* ((negative (= (%fasl-read-octet) 1))
                  (count (%fasl-read-unsigned))
                  (value 0))
             (dotimes (index count)
               (setq value (+ value (ash (%fasl-read-unsigned) (* 30 index)))))
             (if negative (- value) value)))
      ((4) (let ((numerator (%fasl-read))) (/ numerator (%fasl-read))))
      ((5) (let ((high (%fasl-read-unsigned))) (%double-from-bits high (%fasl-read-unsigned))))
      ((21) (let ((real (%fasl-read))) (complex real (%fasl-read))))
      ((22) (let* ((element-type (%fasl-read)) (dimensions (%fasl-read))
                   (fill-pointer (%fasl-read)) (adjustable (%fasl-read))
                   (array (make-array dimensions :element-type element-type
                                                 :fill-pointer fill-pointer :adjustable adjustable)))
              (%fasl-note array)
              (dotimes (index (array-total-size array) array)
                (setf (row-major-aref array index) (%fasl-read)))))
      ((6) (code-char (%fasl-read-unsigned)))
      ((7) (let ((string (make-string (%fasl-read-unsigned))))
             (%fasl-note string)
             (dotimes (index (length string) string)
               (setf (char string index) (code-char (%fasl-read-unsigned))))))
      ((8) (let* ((package-name (if (= (%fasl-read-octet) 1) (%fasl-read-text) nil))
                  (name (%fasl-read-text)))
             (%fasl-note (if package-name
                             (values (intern name (or (find-package package-name)
                                                      (error "No package named ~S, for ~A."
                                                             package-name name))))
                             (make-symbol name)))))
      ((9) (%fasl-read-list))
      ((10) (let ((vector (make-array (%fasl-read-unsigned))))
              (%fasl-note vector)
              (dotimes (index (length vector) vector)
                (setf (svref vector index) (%fasl-read)))))
      ((11) (let ((octets (make-array (%fasl-read-unsigned) :element-type '(unsigned-byte 8))))
              (%fasl-note octets)
              (dotimes (index (length octets) octets)
                (setf (aref octets index) (%fasl-read-octet)))))
      ((12) (let ((octets (make-array (%fasl-read-unsigned) :element-type '(unsigned-byte 8))))
              (dotimes (index (length octets))
                (setf (aref octets index) (%fasl-read-octet)))
              (%fasl-note (%native-hook (%make-code octets (%fasl-read))))))
      ((13) (%fasl-object (%fasl-read-unsigned)))
      ((14) (let ((name (%fasl-read-text)))
              (%fasl-note (or (find-package name) (error "No package named ~S." name)))))
      ((15) (let* ((version (%fasl-read)) (pathname (pathname (%fasl-read-text))))
              (%structure-set pathname 5 version)
              (%fasl-note pathname)))
      ((16) (let ((object (funcall (%make-function (%fasl-read)))))
              (%fasl-note object)
              (let ((initialization (%fasl-read)))
                (when initialization (funcall (%make-function initialization))))
              ;; The initialization forms deferred from objects made within
              ;; the creation form of this one.
              (dotimes (index (%fasl-read-unsigned))
                (funcall (%make-function (%fasl-read))))
              object))
      ((17) (let ((table (make-hash-table :test (%fasl-read))))
              (%fasl-note table)
              (dotimes (index (%fasl-read-unsigned) table)
                (let ((key (%fasl-read)))
                  (setf (gethash key table) (%fasl-read))))))
      ((18) (%fasl-note (funcall (%make-function (%fasl-read)))))
      (t (error "Unknown operation ~D in a compiled file." operation)))))

(defun %fasl-read-list ()
  "Reads a chain of conses, after its first operation, and its final cdr."
  (let* ((head (cons nil nil)) (cell head))
    (%fasl-note head)
    (setf (car head) (%fasl-read))
    (loop (if (and (< *%fasl-position* (length *%fasl-input*))
                   (= (aref *%fasl-input* *%fasl-position*) +fasl-cons+))
              (let ((next (cons nil nil)))
                (setq *%fasl-position* (+ *%fasl-position* 1))
                (%fasl-note next)
                (setf (cdr cell) next)
                (setq cell next)
                (setf (car next) (%fasl-read)))
              (progn (setf (cdr cell) (%fasl-read))
                     (return head))))))

(defconstant +fasl-magic+ "EIGLFASL")

(defun %fasl-file-p (pathname)
  "True when the file PATHNAME begins as a FASL does."
  (ignore-errors
   (with-open-file (stream pathname :element-type '(unsigned-byte 8))
     (dotimes (index (length +fasl-magic+) t)
       (unless (eql (read-byte stream nil nil) (char-code (char +fasl-magic+ index)))
         (return nil))))))

(defun %load-fasl (pathname print)
  "Loads the FASL PATHNAME: rebuilds its objects and calls the code of each of
its top-level forms in turn."
  (let ((*%fasl-input* (%read-whole-file (namestring pathname)))
        (*%fasl-position* (length +fasl-magic+))
        (*%fasl-objects* (make-hash-table))
        (*%fasl-object-count* 0)
        (*package* *package*))
    (let ((version (%fasl-read-unsigned))
          (key (%fasl-read-unsigned)))
      (unless (and (= version +fasl-version+) (= key (%fasl-key)))
        (error "The compiled file ~A was compiled for another version of EigenLisp." (namestring pathname))))
    (loop (let ((operation (%fasl-read-octet)))
            (cond ((= operation +fasl-end+) (return t))
                  ((= operation +fasl-top-level+)
                   (let ((values (multiple-value-list (funcall (%make-function (%fasl-read))))))
                     (when print (format t "~&~{~S~^ ~}~%" values))))
                  (t (error "Unknown operation ~D at the top level of a compiled file." operation)))))))

;;; Processing of top-level forms (CLHS 3.2.3.1)
;;;
;;; PROGN, LOCALLY without declarations and EVAL-WHEN are processed form by
;;; form, and macro forms are expanded. A LOCALLY with declarations, MACROLET
;;; and SYMBOL-MACROLET are compiled as a whole, so that the forms within them
;;; are not processed as top-level forms.

(defun %compile-file-emit (form)
  "Writes the code of the top-level FORM."
  (%fasl-octet +fasl-top-level+)
  (%fasl-write (%compile-to-code form)))

(defun %compile-file-form (form compile-time-too)
  "Processes the top-level FORM of a file, evaluating it at compile time when
COMPILE-TIME-TOO is true."
  (cond ((and (consp form) (eq (car form) 'progn))
         (dolist (subform (cdr form)) (%compile-file-form subform compile-time-too)))
        ((and (consp form) (eq (car form) 'locally)
              (not (and (consp (cadr form)) (eq (car (cadr form)) 'declare))))
         (dolist (subform (cdr form)) (%compile-file-form subform compile-time-too)))
        ((and (consp form) (eq (car form) 'eval-when))
         (let* ((situations (cadr form))
                (ct (or (member :compile-toplevel situations) (member 'compile situations)))
                (lt (or (member :load-toplevel situations) (member 'load situations)))
                (e (or (member :execute situations) (member 'eval situations))))
           (cond (lt (dolist (subform (cddr form))
                       (%compile-file-form subform (or ct (and e compile-time-too)))))
                 ((or ct (and e compile-time-too)) (dolist (subform (cddr form)) (eval subform))))))
        ((and (consp form) (symbolp (car form)) (macro-function (car form))
              (not (special-operator-p (car form))))
         ;; A function defined in the file, which later calls in the file may
         ;; refer to (CLHS 3.2.2.3).
         (when (and (eq (car form) 'defun) (symbolp (cadr form)))
           (push (cadr form) *%file-functions*))
         (%compile-file-form (macroexpand-1 form) compile-time-too))
        (t (when compile-time-too (eval form))
           (%compile-file-emit form))))

;;; The interface

(defvar *compile-file-pathname* nil "The pathname given to COMPILE-FILE, while it runs.")
(defvar *compile-file-truename* nil "The truename of the file COMPILE-FILE compiles, while it runs.")

(defun compile-file-pathname (input-file &key output-file &allow-other-keys)
  "The pathname COMPILE-FILE writes for INPUT-FILE and OUTPUT-FILE (CLHS,
COMPILE-FILE-PATHNAME)."
  (let ((input (merge-pathnames input-file)))
    (if output-file
        (merge-pathnames output-file (make-pathname :type *fasl-type* :defaults input))
        (make-pathname :type *fasl-type* :defaults input))))

(defun compile-file (input-file &key output-file (verbose *compile-verbose*) (print *compile-print*)
                                     external-format)
  "Compiles the file INPUT-FILE into a FASL, and returns its truename, whether
warnings were signaled, and whether errors or warnings other than style
warnings were (CLHS, COMPILE-FILE)."
  (let* ((input (merge-pathnames input-file))
         (truename (or (probe-file input) (error 'file-error :pathname input)))
         (output (compile-file-pathname input :output-file output-file))
         (warnings-p nil)
         (failure-p nil)
         (*%fasl-octets* nil)
         (*%fasl-table* (make-hash-table :test 'eq))
         (*%fasl-count* 0)
         (*%fasl-in-progress* nil)
         (*%fasl-deferred* nil)
         (*%file-functions* nil)
         (*compile-file-pathname* input)
         (*compile-file-truename* truename)
         (*package* *package*))
    (when verbose (format t "~&; compiling ~A~%" (namestring truename)))
    (map nil #'%fasl-octet (map 'list #'char-code +fasl-magic+))
    (%fasl-unsigned +fasl-version+)
    (%fasl-unsigned (%fasl-key))
    (let ((previous-hook *load-time-value-hook*))
      (unwind-protect
           (progn
             (setq *load-time-value-hook* #'%make-load-time-value)
             (handler-bind ((warning (lambda (condition)
                                       (setq warnings-p t)
                                       (unless (typep condition 'style-warning) (setq failure-p t)))))
               (with-open-file (stream truename)
                 (let ((eof (list :eof)))
                   (loop (let ((form (read stream nil eof)))
                           (when (eq form eof) (return))
                           (when print (format t "~&; ~S~%" (if (consp form) (car form) form)))
                           (handler-case (%compile-file-form form nil)
                             (error (condition)
                               (setq warnings-p t)
                               (setq failure-p t)
                               (format *error-output* "~&; error while compiling a form: ~A~%" condition)
                               (%compile-file-emit
                                `(error "A form of this file could not be compiled: ~A"
                                        ,(princ-to-string condition)))))))))))
        (setq *load-time-value-hook* previous-hook)))
    (%fasl-octet +fasl-end+)
    (with-open-file (stream output :direction :output :element-type '(unsigned-byte 8)
                                   :if-exists :supersede)
      (write-sequence (coerce (nreverse *%fasl-octets*) '(vector (unsigned-byte 8))) stream))
    (values (truename output) warnings-p failure-p)))

(defmacro with-compilation-unit ((&rest options) &body body)
  "Evaluates BODY; the warnings deferred to the end of a compilation unit are
signaled when it ends, and Core defers none (CLHS, WITH-COMPILATION-UNIT)."
  `(progn ,@body))
