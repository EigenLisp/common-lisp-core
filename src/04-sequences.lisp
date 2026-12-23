;;;; 04-sequences.lisp
;;;; Characters, lists, vectors, strings, sequences and hash tables.
;;;;
;;;; Copyright (c) 2026 The EigenLisp Contributors. MIT License.
;;;;
;;;; Vectors are simple: a simple vector (widetag #x1F), a string of characters
;;;; in 32-bit words (#x2F), or a vector of octets (#x3F), each with its length
;;;; in its first slot. Arrays of other ranks, fill pointers and adjustable
;;;; arrays are not part of the proof of concept.
;;;;
;;;; Several functions of the bootstrap layer are redefined here with their
;;;; full lambda lists. The compiler calls them as soon as they are redefined,
;;;; so each is defined after the functions it calls.

;;; Structures: instances (widetag #x7F) whose first slot names their type.
;;; Core uses them for objects of built-in types, such as hash tables, until
;;; CLOS is defined.

(defun %make-structure (type size)
  (let ((structure (%allocate-object 127 (+ size 1) (+ size 1))))
    (%object-set structure 0 type)
    structure))
(defun %structure-p (object) (%fixnum-equal (%widetag-of object) 127))
(defun %structure-type (object) (if (%structure-p object) (%object-ref object 0) nil))
(defun %structure-ref (structure index) (%object-ref structure (+ index 1)))
(defun %structure-set (structure index value) (%object-set structure (+ index 1) value) value)
(%set-setf-expander '%structure-ref
                    (lambda (arguments value) `(%structure-set ,@arguments ,value)))

;;; Characters

(defun char-code (character) (%character-code character))
(defun code-char (code) (%make-character code))
(defun char-int (character) (%character-code character))
(defconstant char-code-limit 1114112)

(defun upper-case-p (character)
  (let ((code (char-code character))) (and (<= 65 code) (<= code 90))))
(defun lower-case-p (character)
  (let ((code (char-code character))) (and (<= 97 code) (<= code 122))))
(defun both-case-p (character) (or (upper-case-p character) (lower-case-p character)))
(defun alpha-char-p (character) (both-case-p character))
(defun char-upcase (character)
  (if (lower-case-p character) (code-char (- (char-code character) 32)) character))
(defun char-downcase (character)
  (if (upper-case-p character) (code-char (+ (char-code character) 32)) character))
(defun graphic-char-p (character)
  (let ((code (char-code character))) (or (<= 32 code 126) (<= 160 code))))

(defun digit-char-p (character &optional (radix 10))
  "The weight of CHARACTER as a digit in RADIX, or NIL."
  (let* ((code (char-code character))
         (weight (cond ((<= 48 code 57) (- code 48))
                       ((<= 65 code 90) (- code 55))
                       ((<= 97 code 122) (- code 87))
                       (t nil))))
    (if (and weight (< weight radix)) weight nil)))
(defun alphanumericp (character) (or (alpha-char-p character) (digit-char-p character)))
(defun digit-char (weight &optional (radix 10))
  (cond ((or (< weight 0) (>= weight radix)) nil)
        ((< weight 10) (code-char (+ weight 48)))
        (t (code-char (+ weight 55)))))

(defun %char-compare-all (test characters key)
  (cond ((null (cdr characters)) t)
        ((funcall test (char-code (funcall key (car characters)))
                  (char-code (funcall key (cadr characters))))
         (%char-compare-all test (cdr characters) key))
        (t nil)))
(defun char= (character &rest characters)
  (%char-compare-all #'= (cons character characters) #'identity))
(defun char/= (character &rest characters)
  (cond ((null characters) t)
        ((member character characters :test #'char=) nil)
        (t (apply #'char/= characters))))
(defun char< (character &rest characters)
  (%char-compare-all #'< (cons character characters) #'identity))
(defun char> (character &rest characters)
  (%char-compare-all #'> (cons character characters) #'identity))
(defun char<= (character &rest characters)
  (%char-compare-all #'<= (cons character characters) #'identity))
(defun char>= (character &rest characters)
  (%char-compare-all #'>= (cons character characters) #'identity))
(defun char-equal (character &rest characters)
  (%char-compare-all #'= (cons character characters) #'char-upcase))
(defun char-lessp (character &rest characters)
  (%char-compare-all #'< (cons character characters) #'char-upcase))

;;; Lists

(defun %key (key object) (if key (funcall key object) object))
(defun %test (test item object) (funcall (or test #'eql) item object))

(defun member (item list &key key test)
  "The tail of LIST whose first element satisfies TEST with ITEM."
  (do ((tail list (cdr tail)))
      ((null tail) nil)
    (when (%test test item (%key key (car tail))) (return tail))))
(defun member-if (predicate list &key key)
  (do ((tail list (cdr tail)))
      ((null tail) nil)
    (when (funcall predicate (%key key (car tail))) (return tail))))

(defun assoc (item alist &key key test)
  "The first pair of ALIST whose car satisfies TEST with ITEM."
  (dolist (pair alist nil)
    (when (and pair (%test test item (%key key (car pair)))) (return pair))))
(defun assoc-if (predicate alist &key key)
  (dolist (pair alist nil)
    (when (and pair (funcall predicate (%key key (car pair)))) (return pair))))
(defun rassoc (item alist &key key test)
  (dolist (pair alist nil)
    (when (and pair (%test test item (%key key (cdr pair)))) (return pair))))

(defun list-length (list)
  "The length of LIST, or NIL when it is circular."
  (do ((n 0 (+ n 2))
       (fast list (cddr fast))
       (slow list (cdr slow)))
      (nil)
    (when (endp fast) (return n))
    (when (endp (cdr fast)) (return (+ n 1)))
    (when (and (eq fast slow) (> n 0)) (return nil))))
(defun endp (list) (null list))

(defun copy-list (list)
  (if (consp list) (cons (car list) (copy-list (cdr list))) list))
(defun copy-tree (tree)
  (if (consp tree) (cons (copy-tree (car tree)) (copy-tree (cdr tree))) tree))
(defun revappend (list tail)
  (if (null list) tail (revappend (cdr list) (cons (car list) tail))))
(defun nreconc (list tail) (revappend list tail))
(defun nconc (&rest lists)
  (cond ((null lists) nil)
        ((null (car lists)) (apply #'nconc (cdr lists)))
        (t (let ((rest (apply #'nconc (cdr lists))))
             (setf (cdr (last (car lists))) rest)
             (car lists)))))
(defun butlast (list &optional (n 1))
  (let ((length (length list)))
    (if (<= length n) nil (subseq list 0 (- length n)))))
(defun nthcdr (n list) (if (or (= n 0) (null list)) list (nthcdr (- n 1) (cdr list))))
(defun nth (n list) (car (nthcdr n list)))
(defun last (list &optional (n 1))
  (let ((length (do ((tail list (cdr tail)) (count 0 (+ count 1))) ((atom tail) count))))
    (nthcdr (max 0 (- length n)) list)))
(defun fourth (list) (nth 3 list))
(defun fifth (list) (nth 4 list))
(defun make-list (size &key initial-element)
  (let ((list nil)) (dotimes (i size list) (push initial-element list))))
(defun acons (key datum alist) (cons (cons key datum) alist))
(defun pairlis (keys data &optional alist)
  (if (null keys) alist (acons (car keys) (car data) (pairlis (cdr keys) (cdr data) alist))))

(defun getf (plist indicator &optional default)
  (do ((tail plist (cddr tail)))
      ((null tail) default)
    (when (eq (car tail) indicator) (return (cadr tail)))))

(defun adjoin (item list &key key test)
  (if (member (%key key item) list :key key :test test) list (cons item list)))
(defun union (list-1 list-2 &key key test)
  (let ((result list-2))
    (dolist (item list-1 result)
      (unless (member (%key key item) list-2 :key key :test test) (push item result)))))
(defun intersection (list-1 list-2 &key key test)
  (let ((result nil))
    (dolist (item list-1 (nreverse result))
      (when (member (%key key item) list-2 :key key :test test) (push item result)))))
(defun set-difference (list-1 list-2 &key key test)
  (let ((result nil))
    (dolist (item list-1 (nreverse result))
      (unless (member (%key key item) list-2 :key key :test test) (push item result)))))
(defun subsetp (list-1 list-2 &key key test)
  (dolist (item list-1 t)
    (unless (member (%key key item) list-2 :key key :test test) (return nil))))

;;; The mapping functions take any number of lists, and stop at the shortest.
(defun %cars (lists) (if (null lists) nil (cons (car (car lists)) (%cars (cdr lists)))))
(defun %cdrs (lists) (if (null lists) nil (cons (cdr (car lists)) (%cdrs (cdr lists)))))
(defun %any-empty (lists)
  (cond ((null lists) nil) ((atom (car lists)) t) (t (%any-empty (cdr lists)))))

(defun mapcar (function list &rest lists)
  (let ((lists (cons list lists)) (result nil))
    (loop (when (%any-empty lists) (return (nreverse result)))
          (push (apply function (%cars lists)) result)
          (setq lists (%cdrs lists)))))
(defun mapc (function list &rest lists)
  (let ((lists (cons list lists)))
    (loop (when (%any-empty lists) (return list))
          (apply function (%cars lists))
          (setq lists (%cdrs lists)))))
(defun mapcan (function list &rest lists)
  (apply #'nconc (apply #'mapcar function list lists)))
(defun maplist (function list &rest lists)
  (let ((lists (cons list lists)) (result nil))
    (loop (when (%any-empty lists) (return (nreverse result)))
          (push (apply function lists) result)
          (setq lists (%cdrs lists)))))
(defun mapl (function list &rest lists)
  (let ((lists (cons list lists)))
    (loop (when (%any-empty lists) (return list))
          (apply function lists)
          (setq lists (%cdrs lists)))))

;;; Vectors

(defun simple-vector-p (object) (%fixnum-equal (%widetag-of object) 31))
(defun stringp (object) (%fixnum-equal (%widetag-of object) 47))
(defun %octet-vector-p (object) (%fixnum-equal (%widetag-of object) 63))
(defun vectorp (object) (or (simple-vector-p object) (stringp object) (%octet-vector-p object)))
(defun arrayp (object) (vectorp object))
(defun simple-string-p (object) (stringp object))
(defun listp (object) (or (null object) (consp object)))
(defun sequencep (object) (or (listp object) (vectorp object)))

(defun %check-index (vector index)
  (if (and (fixnump index) (<= 0 index) (< index (%object-ref vector 0)))
      index
      (error "Index out of range:" (list index (%object-ref vector 0)))))

;;; The places of the vectors; %SET-AREF is defined below.
(%set-setf-expander 'aref (lambda (arguments value) `(%set-aref ,@arguments ,value)))
(%set-setf-expander 'svref (lambda (arguments value) `(%set-aref ,@arguments ,value)))
(%set-setf-expander 'char (lambda (arguments value) `(%set-aref ,@arguments ,value)))
(%set-setf-expander 'schar (lambda (arguments value) `(%set-aref ,@arguments ,value)))

(defun make-string (size &key (initial-element (code-char 32)))
  (let ((string (%allocate-object 47 1 (+ 1 (ash (+ (* size 4) 7) -3)))))
    (%object-set string 0 size)
    (dotimes (i size string) (%raw-set32 string i (char-code initial-element)))))

(defun %make-octets (size initial-element)
  (let ((octets (%allocate-object 63 1 (+ 1 (ash (+ size 7) -3)))))
    (%object-set octets 0 size)
    (dotimes (i size octets) (%raw-set8 octets i initial-element))))

(defun make-array (dimensions &key (element-type t) (initial-element nil initial-element-p)
                                   (initial-contents nil initial-contents-p))
  "Makes a simple vector, string or vector of octets of DIMENSIONS elements."
  (let* ((size (if (consp dimensions)
                   (if (null (cdr dimensions))
                       (car dimensions)
                       (error "Arrays of rank other than 1 are not supported:" dimensions))
                   dimensions))
         (array (cond ((member element-type '(character base-char standard-char))
                       (make-string size :initial-element (if initial-element-p
                                                              initial-element
                                                              (code-char 0))))
                      ((equal element-type '(unsigned-byte 8))
                       (%make-octets size (if initial-element-p initial-element 0)))
                      (t (let ((vector (%make-simple-vector size)))
                           (dotimes (i size vector) (%object-set vector (+ i 1) initial-element)))))))
    (when initial-contents-p
      (let ((i 0))
        (dolist (element (%sequence-list initial-contents))
          (setf (aref array i) element)
          (setq i (+ i 1)))))
    array))

(defun vector (&rest objects) (make-array (length objects) :initial-contents objects))

(defun aref (array index)
  (%check-index array index)
  (cond ((simple-vector-p array) (%object-ref array (+ index 1)))
        ((stringp array) (code-char (%raw-ref32 array index)))
        ((%octet-vector-p array) (%raw-ref8 array index))
        (t (error "Not an array:" array))))
(defun %set-aref (array index value)
  (%check-index array index)
  (cond ((simple-vector-p array) (%object-set array (+ index 1) value))
        ((stringp array) (%raw-set32 array index (char-code value)))
        ((%octet-vector-p array) (%raw-set8 array index value))
        (t (error "Not an array:" array)))
  value)
(defun svref (vector index) (aref vector index))
(defun char (string index) (aref string index))
(defun schar (string index) (aref string index))

(defun array-dimension (array axis) (if (= axis 0) (%object-ref array 0) (error "Bad axis:" axis)))
(defun array-total-size (array) (%object-ref array 0))
(defun array-element-type (array)
  (cond ((stringp array) 'character)
        ((%octet-vector-p array) '(unsigned-byte 8))
        (t t)))

;;; Sequences

;;; The elements of SEQUENCE as a new list, or the list itself.
(defun %sequence-list (sequence)
  (cond ((listp sequence) sequence)
        ((vectorp sequence)
         (let ((result nil))
           (do ((i (- (%object-ref sequence 0) 1) (- i 1)))
               ((< i 0) result)
             (push (aref sequence i) result))))
        (t (error "Not a sequence:" sequence))))

;;; A sequence of the type TYPE (LIST, VECTOR, STRING, or a sequence whose type
;;; is taken) holding the elements of LIST.
(defun %list-sequence (list type)
  (cond ((or (eq type 'list) (listp type)) list)
        ((or (eq type 'string) (stringp type))
         (make-array (length list) :element-type 'character :initial-contents list))
        ((%octet-vector-p type)
         (make-array (length list) :element-type '(unsigned-byte 8) :initial-contents list))
        (t (make-array (length list) :initial-contents list))))

;;; Sequence types (CLHS 17.1, 15.1.2.1)

(defun %expand-type (type)
  "TYPE with the types defined by DEFTYPE at its head expanded."
  (let* ((name (if (consp type) (car type) type))
         (expander (and (symbolp name) (fboundp 'deftype-expander) (deftype-expander name))))
    (if expander (%expand-type (funcall expander (if (consp type) type (list type)) nil)) type)))

(defun %element-kind (element-type)
  "The kind of vector that stores elements of ELEMENT-TYPE: :STRING for
characters, :OCTETS for integers of at most 8 bits, and :VECTOR otherwise."
  (let* ((type (%expand-type element-type))
         (name (if (consp type) (car type) type)))
    (cond ((member name '(character base-char standard-char extended-char)) :string)
          ((eq name 'bit) :octets)
          ((and (eq name 'unsigned-byte) (consp type) (integerp (second type)) (<= (second type) 8)) :octets)
          ((and (eq name 'mod) (consp type) (integerp (second type)) (<= (second type) 256)) :octets)
          (t :vector))))

(defun upgraded-array-element-type (typespec &optional environment)
  "The element type of the most specialized array that can hold elements of
TYPESPEC (CLHS, UPGRADED-ARRAY-ELEMENT-TYPE)."
  (case (%element-kind typespec) (:string 'character) (:octets '(unsigned-byte 8)) (t t)))

(defun %type-size (size)
  "The size of a type specifier, or NIL for *."
  (if (eq size '*) nil size))

(defun %sequence-type (type)
  "The kind of sequence that the type specifier TYPE denotes, :LIST, :CONS,
:NULL, :VECTOR, :STRING or :OCTETS, or NIL when it denotes none; and its size,
or NIL."
  (let* ((type (%expand-type type))
         (name (if (consp type) (car type) type))
         (arguments (if (consp type) (cdr type) nil)))
    (case name
      ((list) (values :list nil))
      ((cons) (values :cons nil))
      ((null) (values :null nil))
      ((string simple-string base-string simple-base-string) (values :string (%type-size (car arguments))))
      ((simple-vector) (values :vector (%type-size (car arguments))))
      ((vector) (values (%element-kind (if arguments (first arguments) t)) (%type-size (second arguments))))
      ((array simple-array)
       (let ((dimensions (second arguments)))
         (if (or (eql dimensions 1) (and (consp dimensions) (null (cdr dimensions))))
             (values (%element-kind (if arguments (first arguments) t))
                     (if (consp dimensions) (%type-size (car dimensions)) nil))
             (values nil nil))))
      (t (values nil nil)))))

(defun %sequence-of-type-p (sequence type)
  "True when SEQUENCE is of the sequence type TYPE."
  (multiple-value-bind (kind size) (%sequence-type type)
    (and (case kind
           ((:list) (listp sequence))
           ((:cons) (consp sequence))
           ((:null) (null sequence))
           ((:string) (stringp sequence))
           ((:octets) (%octet-vector-p sequence))
           ((:vector) (and (vectorp sequence) (not (stringp sequence)) (not (%octet-vector-p sequence)))))
         (or (null size) (= size (length sequence))))))

(defun %make-sequence-of-type (list type)
  "A sequence of the sequence type TYPE holding the elements of LIST; a
TYPE-ERROR when TYPE denotes no sequence, or when its size or kind does not
admit LIST (CLHS 17.1)."
  (multiple-value-bind (kind size) (%sequence-type type)
    (when (or (null kind)
              (and size (/= size (length list)))
              (and (eq kind :cons) (null list))
              (and (eq kind :null) list))
      (error 'type-error :datum list :expected-type type))
    (case kind
      ((:list :cons :null) list)
      ((:string) (make-array (length list) :element-type 'character :initial-contents list))
      ((:octets) (make-array (length list) :element-type '(unsigned-byte 8) :initial-contents list))
      (t (make-array (length list) :initial-contents list)))))

(defun some (predicate sequence &rest sequences)
  (let ((lists (mapcar #'%sequence-list (cons sequence sequences))))
    (loop (when (%any-empty lists) (return nil))
          (let ((value (apply predicate (%cars lists))))
            (when value (return value)))
          (setq lists (%cdrs lists)))))
(defun every (predicate sequence &rest sequences)
  (let ((lists (mapcar #'%sequence-list (cons sequence sequences))))
    (loop (when (%any-empty lists) (return t))
          (unless (apply predicate (%cars lists)) (return nil))
          (setq lists (%cdrs lists)))))
(defun notany (predicate sequence &rest sequences)
  (not (apply #'some predicate sequence sequences)))
(defun notevery (predicate sequence &rest sequences)
  (not (apply #'every predicate sequence sequences)))

(defun length (sequence)
  (if (listp sequence)
      (do ((tail sequence (cdr tail)) (count 0 (+ count 1))) ((atom tail) count))
      (if (vectorp sequence) (%object-ref sequence 0) (error "Not a sequence:" sequence))))

(defun elt (sequence index)
  (if (listp sequence) (nth index sequence) (aref sequence index)))
(%set-setf-expander 'elt
                    (lambda (arguments value) `(%set-elt ,@arguments ,value)))
(defun %set-elt (sequence index value)
  (if (listp sequence) (setf (nth index sequence) value) (setf (aref sequence index) value)))

(defun reverse (sequence) (%list-sequence (revappend (%sequence-list sequence) nil) sequence))
(defun nreverse (sequence) (reverse sequence))

(defun subseq (sequence start &optional end)
  (let* ((list (%sequence-list sequence))
         (end (or end (length list)))
         (result nil))
    (when (or (< start 0) (< end start) (> end (length list)))
      (error "Bad bounds of a subsequence:" (list start end)))
    (do ((tail (nthcdr start list) (cdr tail))
         (i start (+ i 1)))
        ((>= i end))
      (push (car tail) result))
    (%list-sequence (nreverse result) sequence)))

(defun copy-seq (sequence) (subseq sequence 0))

(defun concatenate (result-type &rest sequences)
  (%make-sequence-of-type (apply #'append (mapcar (lambda (s) (copy-list (%sequence-list s))) sequences))
                  result-type))

(defun coerce (object result-type)
  "OBJECT converted to RESULT-TYPE: a sequence type, CHARACTER, a float type,
COMPLEX, FUNCTION or T; OBJECT itself when it is of RESULT-TYPE (CLHS, COERCE)."
  (let* ((type (%expand-type result-type))
         (name (if (consp type) (car type) type)))
    (cond ((eq name t) object)
          ((member name '(float double-float single-float short-float long-float))
           (if (realp object) (float object) (error 'type-error :datum object :expected-type result-type)))
          ((eq name 'complex)
           ;; A real becomes the complex of itself and a zero of its type,
           ;; which for a rational is the rational itself (CLHS 12.1.5.3).
           (let ((part (and (consp type) (cdr type) (cadr type))))
             (cond ((not (numberp object)) (error 'type-error :datum object :expected-type result-type))
                   ((member part '(float double-float single-float short-float long-float))
                    (complex (float (realpart object)) (float (imagpart object))))
                   ((complexp object) object)
                   (t (complex object)))))
          ((member name '(character base-char standard-char))
           (if (characterp object) object (character object)))
          ((eq name 'function)
           (cond ((functionp object) object)
                 ((and (consp object) (eq (car object) 'lambda)) (eval (list 'function object)))
                 ((and (symbolp object) (fboundp object) (not (macro-function object))) (symbol-function object))
                 (t (error 'type-error :datum object :expected-type 'function))))
          ((nth-value 0 (%sequence-type type))
           (if (and (or (listp object) (vectorp object)) (%sequence-of-type-p object type))
               object
               (%make-sequence-of-type (%sequence-list object) result-type)))
          ((typep object type) object)
          (t (error 'type-error :datum object :expected-type result-type)))))

(defun map (result-type function sequence &rest sequences)
  (let ((result (apply #'mapcar function (%sequence-list sequence)
                       (mapcar #'%sequence-list sequences))))
    (if (null result-type) nil (%make-sequence-of-type result result-type))))

(defun map-into (result-sequence function &rest sequences)
  "Stores the results of FUNCTION on the elements of SEQUENCES into the
elements of RESULT-SEQUENCE, as many as the shortest allows, and returns
RESULT-SEQUENCE (CLHS, MAP-INTO)."
  (let ((lists (mapcar #'%sequence-list sequences))
        (count (length result-sequence)))
    (dotimes (index count result-sequence)
      (when (%any-empty lists) (return result-sequence))
      (setf (elt result-sequence index) (apply function (%cars lists)))
      (setq lists (%cdrs lists)))))

(defun make-sequence (result-type size &key (initial-element nil initial-element-p))
  "A sequence of RESULT-TYPE of SIZE elements, each INITIAL-ELEMENT (CLHS,
MAKE-SEQUENCE)."
  (let ((kind (%sequence-type result-type)))
    (%make-sequence-of-type
     (make-list size :initial-element (cond (initial-element-p initial-element)
                                             ((eq kind :string) (code-char 32))
                                             ((eq kind :octets) 0)
                                             (t nil)))
     result-type)))

(defun reduce (function sequence &key key from-end (start 0) end
                                      (initial-value nil initial-value-p))
  (let ((list (mapcar (lambda (x) (%key key x)) (%sequence-list (subseq sequence start end)))))
    (when from-end (setq list (reverse list)))
    (cond ((and (null list) initial-value-p) initial-value)
          ((null list) (funcall function))
          (t (let ((result (if initial-value-p initial-value (pop list))))
               (dolist (x list result)
                 (setq result (if from-end (funcall function x result) (funcall function result x)))))))))

(defun position-if (predicate sequence &key key (start 0) end from-end)
  (let ((found nil) (i 0))
    (dolist (x (%sequence-list sequence) found)
      (when (and (>= i start) (or (null end) (< i end)) (funcall predicate (%key key x)))
        (setq found i)
        (unless from-end (return found)))
      (setq i (+ i 1)))))
(defun position (item sequence &key key test (start 0) end from-end)
  (position-if (lambda (x) (%test test item x)) sequence
               :key key :start start :end end :from-end from-end))
(defun position-if-not (predicate sequence &rest options)
  (apply #'position-if (lambda (x) (not (funcall predicate x))) sequence options))

(defun find-if (predicate sequence &rest options)
  (let ((index (apply #'position-if predicate sequence options)))
    (if index (elt sequence index) nil)))
(defun find (item sequence &key key test (start 0) end from-end)
  (find-if (lambda (x) (%test test item x)) sequence
           :key key :start start :end end :from-end from-end))

(defun count-if (predicate sequence &key key)
  (let ((count 0))
    (dolist (x (%sequence-list sequence) count)
      (when (funcall predicate (%key key x)) (setq count (+ count 1))))))
(defun count (item sequence &key key test)
  (count-if (lambda (x) (%test test item x)) sequence :key key))

(defun remove-if (predicate sequence &key key)
  (let ((result nil))
    (dolist (x (%sequence-list sequence))
      (unless (funcall predicate (%key key x)) (push x result)))
    (%list-sequence (nreverse result) sequence)))
(defun remove-if-not (predicate sequence &key key)
  (remove-if (lambda (x) (not (funcall predicate x))) sequence :key key))
(defun remove (item sequence &key key test)
  (remove-if (lambda (x) (%test test item x)) sequence :key key))
(defun delete (item sequence &rest options) (apply #'remove item sequence options))
(defun delete-if (predicate sequence &rest options) (apply #'remove-if predicate sequence options))
(defun remove-duplicates (sequence &key key test)
  (let ((result nil))
    (dolist (x (%sequence-list sequence))
      (unless (member (%key key x) result :key key :test test) (push x result)))
    (%list-sequence (nreverse result) sequence)))

(defun substitute (new old sequence &key key test)
  (%list-sequence (mapcar (lambda (x) (if (%test test old (%key key x)) new x))
                          (%sequence-list sequence))
                  sequence))

(defun fill (sequence item &key (start 0) end)
  (let ((end (or end (length sequence))))
    (do ((i start (+ i 1))) ((>= i end) sequence) (setf (elt sequence i) item))))

(defun replace (sequence-1 sequence-2 &key (start1 0) end1 (start2 0) end2)
  (let ((end1 (or end1 (length sequence-1))) (end2 (or end2 (length sequence-2))))
    (do ((i start1 (+ i 1)) (j start2 (+ j 1)))
        ((or (>= i end1) (>= j end2)) sequence-1)
      (setf (elt sequence-1 i) (elt sequence-2 j)))))

(defun search (sequence-1 sequence-2 &key from-end test test-not key (start1 0) end1 (start2 0) end2)
  "The index in SEQUENCE-2 of the leftmost, or with FROM-END the rightmost,
subsequence that matches the bounded SEQUENCE-1 element by element, or NIL
(CLHS, SEARCH)."
  (let* ((pattern (if (listp sequence-1) (coerce sequence-1 'simple-vector) sequence-1))
         (text (if (listp sequence-2) (coerce sequence-2 'simple-vector) sequence-2))
         (end1 (or end1 (length pattern)))
         (end2 (or end2 (length text)))
         (count (- end1 start1))
         (result nil))
    (do ((i start2 (+ i 1)))
        ((> (+ i count) end2) result)
      (when (dotimes (j count t)
              (let ((a (%key key (aref pattern (+ start1 j)))) (b (%key key (aref text (+ i j)))))
                (unless (if test-not (not (funcall test-not a b)) (%test test a b)) (return nil))))
        (if from-end (setq result i) (return i))))))

(defun mismatch (sequence-1 sequence-2 &key key test)
  (let ((i 0))
    (do ((a (%sequence-list sequence-1) (cdr a)) (b (%sequence-list sequence-2) (cdr b)))
        ((or (null a) (null b)) (if (and (null a) (null b)) nil i))
      (unless (%test test (%key key (car a)) (%key key (car b))) (return i))
      (setq i (+ i 1)))))

;;; Merge sort: stable.
(defun %merge-lists (a b predicate key)
  (let ((result nil))
    (loop (cond ((null a) (return (revappend result b)))
                ((null b) (return (revappend result a)))
                ((funcall predicate (%key key (car b)) (%key key (car a)))
                 (push (pop b) result))
                (t (push (pop a) result))))))
(defun %sort-list (list predicate key)
  (let ((length (length list)))
    (if (< length 2)
        list
        (let ((half (ash length -1)))
          (%merge-lists (%sort-list (subseq list 0 half) predicate key)
                        (%sort-list (nthcdr half list) predicate key)
                        predicate key)))))
(defun sort (sequence predicate &key key)
  (let ((sorted (%sort-list (%sequence-list sequence) predicate key)))
    (if (listp sequence) sorted (replace sequence sorted))))
(defun stable-sort (sequence predicate &key key) (sort sequence predicate :key key))
(defun merge (result-type sequence-1 sequence-2 predicate &key key)
  (%list-sequence (%merge-lists (%sequence-list sequence-1) (%sequence-list sequence-2) predicate key)
                  result-type))

;;; Strings

(defun string (designator)
  (cond ((stringp designator) designator)
        ((symbolp designator) (symbol-name designator))
        ((characterp designator) (make-string 1 :initial-element designator))
        (t (error "Not a string designator:" designator))))
(defun character (designator)
  (cond ((characterp designator) designator)
        ((= (length (string designator)) 1) (char (string designator) 0))
        (t (error "Not a character designator:" designator))))

(defun %string-compare (a b start1 end1 start2 end2 key)
  "Compares the ranges of the strings A and B; returns -1, 0 or 1 and the index
of the first difference in A."
  (let ((a (string a)) (b (string b)))
    (let ((end1 (or end1 (length a))) (end2 (or end2 (length b))))
      (do ((i start1 (+ i 1)) (j start2 (+ j 1)))
          (nil)
        (cond ((and (>= i end1) (>= j end2)) (return (values 0 i)))
              ((>= i end1) (return (values -1 i)))
              ((>= j end2) (return (values 1 i)))
              (t (let ((x (char-code (funcall key (char a i))))
                       (y (char-code (funcall key (char b j)))))
                   (cond ((< x y) (return (values -1 i)))
                         ((> x y) (return (values 1 i)))))))))))

(defun string= (a b &key (start1 0) end1 (start2 0) end2)
  (= 0 (%string-compare a b start1 end1 start2 end2 #'identity)))
(defun string/= (a b &key (start1 0) end1 (start2 0) end2)
  (multiple-value-bind (c i) (%string-compare a b start1 end1 start2 end2 #'identity)
    (if (= c 0) nil i)))
(defun string< (a b &key (start1 0) end1 (start2 0) end2)
  (multiple-value-bind (c i) (%string-compare a b start1 end1 start2 end2 #'identity)
    (if (= c -1) i nil)))
(defun string> (a b &key (start1 0) end1 (start2 0) end2)
  (multiple-value-bind (c i) (%string-compare a b start1 end1 start2 end2 #'identity)
    (if (= c 1) i nil)))
(defun string-equal (a b &key (start1 0) end1 (start2 0) end2)
  (= 0 (%string-compare a b start1 end1 start2 end2 #'char-upcase)))
(defun string-lessp (a b &key (start1 0) end1 (start2 0) end2)
  (multiple-value-bind (c i) (%string-compare a b start1 end1 start2 end2 #'char-upcase)
    (if (= c -1) i nil)))

(defun string-upcase (designator) (map 'string #'char-upcase (string designator)))
(defun string-downcase (designator) (map 'string #'char-downcase (string designator)))
(defun string-trim (characters designator)
  (string-left-trim characters (string-right-trim characters designator)))
(defun string-left-trim (characters designator)
  (let* ((string (string designator))
         (start (or (position-if (lambda (c) (not (find c characters))) string) (length string))))
    (subseq string start)))
(defun string-right-trim (characters designator)
  (let* ((string (string designator))
         (end (position-if (lambda (c) (not (find c characters))) string :from-end t)))
    (subseq string 0 (if end (+ end 1) 0))))

;;; Equality

(defun equal (a b)
  "True when A and B are structurally similar: conses and strings by their
elements, other objects by EQL."
  (cond ((eql a b) t)
        ((and (consp a) (consp b)) (and (equal (car a) (car b)) (equal (cdr a) (cdr b))))
        ((and (stringp a) (stringp b)) (string= a b))
        ((and (%octet-vector-p a) (%octet-vector-p b)) (every #'eql a b))
        (t nil)))

(defun equalp (a b)
  "True when A and B are EQUAL ignoring case, numbers compare by =, and arrays
by their elements."
  (cond ((eq a b) t)
        ((and (characterp a) (characterp b)) (char-equal a b))
        ((and (numberp a) (numberp b)) (= a b))
        ((and (consp a) (consp b)) (and (equalp (car a) (car b)) (equalp (cdr a) (cdr b))))
        ((and (vectorp a) (vectorp b))
         (and (= (length a) (length b)) (every #'equalp a b)))
        ((and (hash-table-p a) (hash-table-p b))
         (and (= (hash-table-count a) (hash-table-count b))
              (eq (hash-table-test a) (hash-table-test b))
              (block compare
                (maphash (lambda (key value)
                           (multiple-value-bind (other found) (gethash key b)
                             (unless (and found (equalp value other)) (return-from compare nil))))
                         a)
                t)))
        ;; Structures of the same type, slot by slot (CLHS, EQUALP), once CLOS is
        ;; defined.
        ((and (%structure-p a) (%structure-p b) (fboundp '%structure-class-p)
              (%instance-p a) (eq (%instance-class a) (%instance-class b))
              (%structure-class-p (%instance-class a)))
         (dotimes (index (length (%class-slots (%instance-class a))) t)
           (unless (equalp (%object-ref a (+ index 1)) (%object-ref b (+ index 1))) (return nil))))
        (t nil)))

;;; Hash tables: a structure of type HASH-TABLE whose slots are the test, the
;;; count and the vector of buckets, each a list of (key . value) pairs.

(defun %string-hash (string)
  (let ((hash 0))
    (dotimes (i (length string) hash)
      (setq hash (logand (+ (* hash 31) (char-code (char string i))) 1073741823)))))

;;; A hash of OBJECT consistent with the test: equal objects have equal hashes.
;;; Objects that move with the collector and have no contents to hash fall in
;;; one bucket.
(defun sxhash (object) (%hash object 'equal 4))
(defun %hash (object test depth)
  ;; Numbers that are EQUALP are equal by =, whatever their types (CLHS, EQUALP).
  (cond ((and (eq test 'equalp) (numberp object)) 0)
        ((fixnump object) (logand object 1073741823))
        ((characterp object)
         (if (eq test 'equalp) (char-code (char-upcase object)) (char-code object)))
        ((symbolp object) (%string-hash (symbol-name object)))
        ((bignump object) (logand (reduce #'+ (%integer-mag object)) 1073741823))
        ((ratiop object)
         (logand (logxor (%hash (numerator object) test depth) (%hash (denominator object) test depth))
                 1073741823))
        ((complexp object)
         (logand (logxor (%hash (realpart object) test depth) (* 3 (%hash (imagpart object) test depth)))
                 1073741823))
        ((double-float-p object)
         (if (eq test 'equalp)
             0
             (logand (logxor (%double-high-bits object) (%double-low-bits object)) 1073741823)))
        ((member test '(eq eql)) 0)
        ((stringp object)
         (%string-hash (if (eq test 'equalp) (string-upcase object) object)))
        ((and (consp object) (> depth 0))
         (logand (+ (* 31 (%hash (car object) test (- depth 1))) (%hash (cdr object) test (- depth 1)))
                 1073741823))
        (t 0)))

(defun make-hash-table (&key (test 'eql) (size 64))
  (let ((table (%make-structure 'hash-table 3))
        (test (cond ((symbolp test) test)
                    ((eq test #'eq) 'eq)
                    ((eq test #'eql) 'eql)
                    ((eq test #'equal) 'equal)
                    ((eq test #'equalp) 'equalp)
                    (t (error "Unsupported hash table test:" test)))))
    (%structure-set table 0 test)
    (%structure-set table 1 0)
    (%structure-set table 2 (make-array (max size 8) :initial-element nil))
    table))
(defun hash-table-p (object) (eq (%structure-type object) 'hash-table))
(defun hash-table-test (table) (%structure-ref table 0))
(defun hash-table-count (table) (%structure-ref table 1))

(defun %bucket-index (table key)
  (mod (%hash key (hash-table-test table) 4) (length (%structure-ref table 2))))
(defun %hash-pair (table key)
  (assoc key (svref (%structure-ref table 2) (%bucket-index table key))
         :test (symbol-function (hash-table-test table))))

(defun gethash (key table &optional default)
  "The value of KEY in TABLE, and whether it was found."
  (let ((pair (%hash-pair table key)))
    (if pair (values (cdr pair) t) (values default nil))))
(defun %set-gethash (key table value)
  (let ((pair (%hash-pair table key)))
    (if pair
        (setf (cdr pair) value)
        (let ((buckets (%structure-ref table 2)) (index (%bucket-index table key)))
          (setf (svref buckets index) (cons (cons key value) (svref buckets index)))
          (%structure-set table 1 (+ (hash-table-count table) 1))
          (when (> (hash-table-count table) (* 2 (length buckets))) (%rehash table))
          value))))
(%set-setf-expander 'gethash
                    (lambda (arguments value)
                      `(%set-gethash ,(first arguments) ,(second arguments) ,value)))

(defun %rehash (table)
  (let ((pairs nil))
    (maphash (lambda (key value) (push (cons key value) pairs)) table)
    (%structure-set table 2 (make-array (* 4 (length (%structure-ref table 2))) :initial-element nil))
    (%structure-set table 1 0)
    (dolist (pair pairs) (%set-gethash (car pair) table (cdr pair)))))

(defun remhash (key table)
  (let* ((buckets (%structure-ref table 2))
         (index (%bucket-index table key))
         (pair (%hash-pair table key)))
    (when pair
      (setf (svref buckets index) (remove pair (svref buckets index) :test #'eq))
      (%structure-set table 1 (- (hash-table-count table) 1))
      t)))
(defun clrhash (table)
  (fill (%structure-ref table 2) nil)
  (%structure-set table 1 0)
  table)
(defun maphash (function table)
  (let ((buckets (%structure-ref table 2)))
    (dotimes (i (length buckets) nil)
      (dolist (pair (copy-list (svref buckets i)))
        (funcall function (car pair) (cdr pair))))))
