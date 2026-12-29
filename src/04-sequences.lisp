;;;; 04-sequences.lisp
;;;; Characters, lists, vectors, strings, sequences and hash tables.
;;;;
;;;; Copyright (c) 2026 The EigenLisp Contributors. MIT License.
;;;;
;;;; Arrays are described with their functions below.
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

(defun char-code (character)
  "The code of CHARACTER; a TYPE-ERROR for any other object. The other
functions of characters here go through it."
  (unless (characterp character) (error 'type-error :datum character :expected-type 'character))
  (%character-code character))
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
  ;; The last argument may be any object (CLHS, NCONC).
  (cond ((null lists) nil)
        ((null (cdr lists)) (car lists))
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
  (unless (and (integerp size) (>= size 0))
    (error 'type-error :datum size :expected-type '(integer 0)))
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
  ;; The lists must be proper lists (CLHS, MAPCAR): a tail that is neither a
  ;; cons nor NIL signals a TYPE-ERROR.
  (cond ((null lists) nil)
        ((null (car lists)) t)
        ((atom (car lists)) (error 'type-error :datum (car lists) :expected-type 'list))
        (t (%any-empty (cdr lists)))))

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

;;; Element types

(defun %expand-type (type)
  "TYPE with the types defined by DEFTYPE at its head expanded."
  (let* ((name (if (consp type) (car type) type))
         (expander (and (symbolp name) (fboundp 'deftype-expander) (deftype-expander name))))
    (if expander (%expand-type (funcall expander (if (consp type) type (list type)) nil)) type)))

(defun %element-kind (element-type)
  "The kind of vector that stores elements of ELEMENT-TYPE: :NOTHING for the
type NIL, :STRING for characters, :BITS for bits, :OCTETS for other integers of
at most 8 bits, and :VECTOR otherwise."
  (let* ((type (%expand-type element-type))
         (name (if (consp type) (car type) type))
         (size (and (consp type) (consp (cdr type)) (integerp (second type)) (second type))))
    (cond ((null type) :nothing)
          ((member name '(character base-char standard-char extended-char)) :string)
          ((eq name 'bit) :bits)
          ((and (eq name 'unsigned-byte) size (= size 1)) :bits)
          ((and (eq name 'mod) size (<= size 2)) :bits)
          ((and (eq name 'unsigned-byte) size (<= size 8)) :octets)
          ((and (eq name 'mod) size (<= size 256)) :octets)
          (t :vector))))

;;; Arrays (CLHS 15)

;;; Five kinds of simple vector hold elements themselves, each with its length
;;; in its first slot: a simple vector (widetag #x1F), a simple string of
;;; characters in 32-bit words (#x2F), a vector of octets (#x3F), a simple bit
;;; vector (#xBF), whose bits are packed eight to an octet, least significant
;;; first, and a simple vector of element type NIL (#xEF), which holds no
;;; elements: no object is of type NIL, and reading or writing an element
;;; signals a TYPE-ERROR (plan decision 2.13). Every other array is an array
;;; header (#xCF), whose slots are: 0, its data, a simple vector of its own or,
;;; when it is displaced, the array it is displaced to; 1, its displaced index
;;; offset; 2, its fill pointer, or NIL; 3, the list of its dimensions; 4, its
;;; total size; 5, whether it is displaced; and 6, whether it is adjustable.

(defconstant array-rank-limit 65536
  "The upper exclusive bound on the rank of an array.")
(defconstant array-dimension-limit 4611686018427387903
  "The upper exclusive bound on each dimension of an array.")
(defconstant array-total-size-limit 4611686018427387903
  "The upper exclusive bound on the total size of an array.")

(defun simple-vector-p (object) (%fixnum-equal (%widetag-of object) 31))
(defun %character-string-p (object) (%fixnum-equal (%widetag-of object) 47))
(defun %nil-vector-p (object) (%fixnum-equal (%widetag-of object) 239))
(defun simple-string-p (object)
  "Whether OBJECT is a simple string: a simple vector of characters, or of the
type NIL, a subtype of CHARACTER (CLHS 15.1.2.2)."
  (or (%character-string-p object) (%nil-vector-p object)))
(defun %octet-vector-p (object) (%fixnum-equal (%widetag-of object) 63))
(defun simple-bit-vector-p (object) (%fixnum-equal (%widetag-of object) 191))
(defun %array-header-p (object) (%fixnum-equal (%widetag-of object) 207))
(defun %simple-1d-p (object)
  (or (simple-vector-p object) (simple-string-p object) (%octet-vector-p object)
      (simple-bit-vector-p object)))

(defun %header-ref (header slot) (%object-ref header slot))

(defun %storage-kind (array)
  "The kind of the elements that ARRAY stores: :VECTOR, :STRING, :OCTETS, :BITS
or :NOTHING."
  (cond ((simple-vector-p array) :vector)
        ((%character-string-p array) :string)
        ((%nil-vector-p array) :nothing)
        ((%octet-vector-p array) :octets)
        ((simple-bit-vector-p array) :bits)
        (t (%storage-kind (%header-ref array 0)))))

(defun arrayp (object) (or (%simple-1d-p object) (%array-header-p object)))
(defun vectorp (object)
  (or (%simple-1d-p object)
      (and (%array-header-p object) (null (cdr (%header-ref object 3))) (consp (%header-ref object 3)))))
(defun stringp (object)
  "Whether OBJECT is a string: a vector of characters, or of the type NIL."
  (and (vectorp object) (member (%storage-kind object) '(:string :nothing)) t))
(defun bit-vector-p (object) (and (vectorp object) (eq (%storage-kind object) :bits)))
(defun listp (object) (or (null object) (consp object)))
(defun sequencep (object) (or (listp object) (vectorp object)))

(defun %check-array (object)
  (unless (arrayp object) (error 'type-error :datum object :expected-type 'array))
  object)

(defun %index-error (index bound)
  (error 'type-error :datum index :expected-type (list 'integer 0 (list bound))))

;;; Storage

(defun %make-storage (kind size initial-element)
  "A simple vector of KIND holding SIZE elements, each INITIAL-ELEMENT."
  (case kind
    ((:nothing)
     (let ((vector (%allocate-object 239 1 1)))
       (%object-set vector 0 size)
       vector))
    ((:string)
     (let ((string (%allocate-object 47 1 (+ 1 (ash (+ (* size 4) 7) -3)))))
       (%object-set string 0 size)
       (let ((code (char-code initial-element)))
         (dotimes (i size string) (%raw-set32 string i code)))))
    ((:octets)
     (let ((octets (%allocate-object 63 1 (+ 1 (ash (+ size 7) -3)))))
       (%object-set octets 0 size)
       (dotimes (i size octets) (%raw-set8 octets i initial-element))))
    ((:bits)
     (let* ((count (ash (+ size 7) -3))
            (bits (%allocate-object 191 1 (+ 1 (ash (+ count 7) -3))))
            (fill (if (eql initial-element 1) 255 0)))
       (%object-set bits 0 size)
       (dotimes (i count bits) (%raw-set8 bits i fill))))
    (t (let ((vector (%make-simple-vector size)))
         (dotimes (i size vector) (%object-set vector (+ i 1) initial-element))))))

(defun %character-string (string)
  "A simple string of characters with the characters of STRING; a TYPE-ERROR
when STRING is of element type NIL and has elements to read."
  (let ((characters (%sequence-list string)))
    (make-array (length characters) :element-type 'character :initial-contents characters)))

(defun %nil-element-error (vector)
  "Signals the TYPE-ERROR of reading an element of VECTOR, of element type NIL,
which has none."
  (error 'type-error :datum vector :expected-type '(not (array nil))))

(defun %storage-ref (storage index)
  (cond ((simple-vector-p storage) (%object-ref storage (+ index 1)))
        ((%nil-vector-p storage) (%nil-element-error storage))
        ((%character-string-p storage) (code-char (%raw-ref32 storage index)))
        ((%octet-vector-p storage) (%raw-ref8 storage index))
        (t (%fixnum-logand (%fixnum-shift (%raw-ref8 storage (ash index -3)) (- (logand index 7))) 1))))

(defun %storage-set (storage index value)
  (cond ((simple-vector-p storage) (%object-set storage (+ index 1) value))
        ((%nil-vector-p storage) (error 'type-error :datum value :expected-type nil))
        ((%character-string-p storage)
         (unless (characterp value) (error 'type-error :datum value :expected-type 'character))
         (%raw-set32 storage index (char-code value)))
        ((%octet-vector-p storage)
         (unless (and (fixnump value) (<= 0 value 255))
           (error 'type-error :datum value :expected-type '(unsigned-byte 8)))
         (%raw-set8 storage index value))
        (t (unless (or (eql value 0) (eql value 1)) (error 'type-error :datum value :expected-type 'bit))
           (let* ((octet (ash index -3)) (mask (ash 1 (logand index 7)))
                  (old (%raw-ref8 storage octet)))
             (%raw-set8 storage octet (if (eql value 1) (logior old mask) (logand old (- 255 mask)))))))
  value)

(defun %default-element (kind)
  (case kind ((:string) (code-char 0)) ((:octets :bits) 0) (t nil)))

;;; Access by row-major index, without checking bounds: through the headers of
;;; displaced arrays to the storage at the end of the chain.
(defun %row-major-ref (array index)
  (if (%array-header-p array)
      (%row-major-ref (%header-ref array 0) (+ (%header-ref array 1) index))
      (%storage-ref array index)))
(defun %row-major-set (array index value)
  (if (%array-header-p array)
      (%row-major-set (%header-ref array 0) (+ (%header-ref array 1) index) value)
      (%storage-set array index value)))

;;; Dimensions

(defun array-dimensions (array)
  "The list of the dimensions of ARRAY."
  (if (%array-header-p (%check-array array))
      (copy-list (%header-ref array 3))
      (list (%object-ref array 0))))

(defun array-rank (array)
  "The number of dimensions of ARRAY."
  (if (%array-header-p (%check-array array)) (length (%header-ref array 3)) 1))

(defun array-dimension (array axis)
  "The dimension AXIS of ARRAY."
  (let ((dimensions (if (%array-header-p (%check-array array))
                        (%header-ref array 3)
                        (list (%object-ref array 0)))))
    (unless (and (fixnump axis) (<= 0 axis) (< axis (length dimensions)))
      (%index-error axis (length dimensions)))
    (nth axis dimensions)))

(defun array-total-size (array)
  "The number of elements of ARRAY, regardless of its fill pointer."
  (if (%array-header-p (%check-array array)) (%header-ref array 4) (%object-ref array 0)))

(defun array-element-type (array)
  "The element type of ARRAY, as upgraded."
  (case (%storage-kind (%check-array array))
    ((:nothing) nil) ((:string) 'character) ((:octets) '(unsigned-byte 8)) ((:bits) 'bit) (t t)))

(defun adjustable-array-p (array)
  "Whether ARRAY is adjustable."
  (and (%array-header-p (%check-array array)) (%header-ref array 6) t))

(defun array-has-fill-pointer-p (array)
  "Whether ARRAY has a fill pointer."
  (and (%array-header-p (%check-array array)) (%header-ref array 2) t))

(defun array-displacement (array)
  "The array ARRAY is displaced to and its offset, or NIL and 0."
  (if (and (%array-header-p (%check-array array)) (%header-ref array 5))
      (values (%header-ref array 0) (%header-ref array 1))
      (values nil 0)))

(defun array-row-major-index (array &rest subscripts)
  "The row-major index of the element of ARRAY at SUBSCRIPTS."
  (let ((dimensions (array-dimensions array)) (index 0))
    (unless (= (length subscripts) (length dimensions))
      (error 'program-error))
    (do ((s subscripts (cdr s)) (d dimensions (cdr d)))
        ((null s) index)
      (unless (and (fixnump (car s)) (<= 0 (car s)) (< (car s) (car d)))
        (%index-error (car s) (car d)))
      (setq index (+ (* index (car d)) (car s))))))

(defun array-in-bounds-p (array &rest subscripts)
  "Whether SUBSCRIPTS are valid subscripts of ARRAY."
  (let ((dimensions (array-dimensions array)))
    (unless (= (length subscripts) (length dimensions)) (error 'program-error))
    (do ((s subscripts (cdr s)) (d dimensions (cdr d)))
        ((null s) t)
      (unless (and (integerp (car s)) (<= 0 (car s)) (< (car s) (car d))) (return nil)))))

;;; Elements

(defun %check-row-major (array index)
  (let ((size (array-total-size array)))
    (unless (and (fixnump index) (<= 0 index) (< index size)) (%index-error index size))
    index))

(defun aref (array &rest subscripts)
  "The element of ARRAY at SUBSCRIPTS."
  (if (and (%simple-1d-p array) subscripts (null (cdr subscripts)))
      (let ((index (car subscripts)))
        (unless (and (fixnump index) (<= 0 index) (< index (%object-ref array 0)))
          (%index-error index (%object-ref array 0)))
        (%storage-ref array index))
      (%row-major-ref array (apply #'array-row-major-index array subscripts))))

(defun %set-aref (array &rest subscripts-and-value)
  (if (and (%simple-1d-p array) (consp (cdr subscripts-and-value)) (null (cddr subscripts-and-value)))
      (let ((index (car subscripts-and-value)))
        (unless (and (fixnump index) (<= 0 index) (< index (%object-ref array 0)))
          (%index-error index (%object-ref array 0)))
        (%storage-set array index (cadr subscripts-and-value)))
      (%set-aref-general array subscripts-and-value)))
(defun %set-aref-general (array subscripts-and-value)
  (let ((subscripts (butlast subscripts-and-value)) (value (car (last subscripts-and-value))))
    (%row-major-set array (apply #'array-row-major-index array subscripts) value)))

(defun row-major-aref (array index)
  "The element of ARRAY at the row-major INDEX."
  (%row-major-ref array (%check-row-major (%check-array array) index)))
(defun %set-row-major-aref (array index value)
  (%row-major-set array (%check-row-major (%check-array array) index) value))

(defun svref (vector index)
  "The element of the simple vector VECTOR at INDEX."
  (unless (simple-vector-p vector) (error 'type-error :datum vector :expected-type 'simple-vector))
  (aref vector index))
(defun char (string index)
  "The character of STRING at INDEX."
  (unless (stringp string) (error 'type-error :datum string :expected-type 'string))
  (aref string index))
(defun schar (string index)
  "The character of the simple string STRING at INDEX."
  (unless (simple-string-p string) (error 'type-error :datum string :expected-type 'simple-string))
  (aref string index))
(defun bit (bit-array &rest subscripts)
  "The bit of BIT-ARRAY at SUBSCRIPTS."
  (unless (and (arrayp bit-array) (eq (%storage-kind bit-array) :bits))
    (error 'type-error :datum bit-array :expected-type '(array bit)))
  (apply #'aref bit-array subscripts))
(defun sbit (bit-array &rest subscripts)
  "The bit of the simple bit array BIT-ARRAY at SUBSCRIPTS."
  (unless (and (arrayp bit-array) (eq (%storage-kind bit-array) :bits)
               (or (simple-bit-vector-p bit-array) (%simple-header-p bit-array)))
    (error 'type-error :datum bit-array :expected-type '(simple-array bit)))
  (apply #'aref bit-array subscripts))

;;; The places of the arrays.
(%set-setf-expander 'aref (lambda (arguments value) `(%set-aref ,@arguments ,value)))
(%set-setf-expander 'row-major-aref (lambda (arguments value) `(%set-row-major-aref ,@arguments ,value)))
(%set-setf-expander 'svref (lambda (arguments value) `(%set-svref ,@arguments ,value)))
(%set-setf-expander 'char (lambda (arguments value) `(%set-char ,@arguments ,value)))
(%set-setf-expander 'schar (lambda (arguments value) `(%set-schar ,@arguments ,value)))
(%set-setf-expander 'bit (lambda (arguments value) `(%set-bit ,@arguments ,value)))
(%set-setf-expander 'sbit (lambda (arguments value) `(%set-bit ,@arguments ,value)))
(defun %set-svref (vector index value)
  (unless (simple-vector-p vector) (error 'type-error :datum vector :expected-type 'simple-vector))
  (%set-aref vector index value))
(defun %set-char (string index value)
  (unless (stringp string) (error 'type-error :datum string :expected-type 'string))
  (%set-aref string index value))
(defun %set-schar (string index value)
  (unless (simple-string-p string) (error 'type-error :datum string :expected-type 'simple-string))
  (%set-aref string index value))
(defun %set-bit (array &rest subscripts-and-value)
  (unless (and (arrayp array) (eq (%storage-kind array) :bits))
    (error 'type-error :datum array :expected-type '(array bit)))
  (apply #'%set-aref array subscripts-and-value))

;;; A header is simple when it is not displaced, not adjustable and has no fill
;;; pointer: it holds an array of a rank other than 1.
(defun %simple-header-p (header)
  (and (%array-header-p header) (not (%header-ref header 5)) (not (%header-ref header 6))
       (null (%header-ref header 2))))
(defun %simple-array-p (object) (or (%simple-1d-p object) (%simple-header-p object)))

;;; Fill pointers

(defun %check-fill-pointer (vector)
  (unless (and (vectorp vector) (array-has-fill-pointer-p vector))
    (error 'type-error :datum vector :expected-type '(and vector (satisfies array-has-fill-pointer-p))))
  vector)

(defun fill-pointer (vector)
  "The fill pointer of VECTOR."
  (%header-ref (%check-fill-pointer vector) 2))
(defun %set-fill-pointer (vector value)
  (%check-fill-pointer vector)
  (unless (and (fixnump value) (<= 0 value (%header-ref vector 4)))
    (%index-error value (+ (%header-ref vector 4) 1)))
  (%object-set vector 2 value)
  value)
(%set-setf-expander 'fill-pointer (lambda (arguments value) `(%set-fill-pointer ,@arguments ,value)))

(defun vector-push (new-element vector)
  "Stores NEW-ELEMENT at the fill pointer of VECTOR and increments it; returns
the index stored at, or NIL when VECTOR is full."
  (let ((index (fill-pointer vector)))
    (if (>= index (%header-ref vector 4))
        nil
        (progn (%row-major-set vector index new-element)
               (%object-set vector 2 (+ index 1))
               index))))

(defun vector-push-extend (new-element vector &optional extension)
  "As VECTOR-PUSH, but first extends VECTOR, which must be adjustable, when it
is full."
  (let ((index (fill-pointer vector)))
    (when (>= index (%header-ref vector 4))
      (unless (adjustable-array-p vector)
        (error 'type-error :datum vector :expected-type '(and vector (satisfies adjustable-array-p))))
      (adjust-array vector (+ (%header-ref vector 4)
                              (max 1 (or extension 0) (%header-ref vector 4)))))
    (%row-major-set vector index new-element)
    (%object-set vector 2 (+ index 1))
    index))

(defun vector-pop (vector)
  "Decrements the fill pointer of VECTOR and returns the element there."
  (let ((index (fill-pointer vector)))
    (when (zerop index) (error "VECTOR-POP of an empty vector:" vector))
    (%object-set vector 2 (- index 1))
    (%row-major-ref vector (- index 1))))

;;; Making arrays

(defun %make-header (data offset fill-pointer dimensions displaced adjustable)
  (let ((header (%allocate-object 207 7 7)))
    (%object-set header 0 data)
    (%object-set header 1 offset)
    (%object-set header 2 fill-pointer)
    (%object-set header 3 dimensions)
    (%object-set header 4 (%product dimensions))
    (%object-set header 5 displaced)
    (%object-set header 6 adjustable)
    header))

(defun %product (numbers)
  (let ((product 1)) (dolist (n numbers product) (setq product (* product n)))))

(defun %check-dimensions (dimensions)
  (let ((list (if (listp dimensions) dimensions (list dimensions))))
    (unless (< (length list) array-rank-limit)
      (error 'type-error :datum dimensions :expected-type (list 'integer 0 array-rank-limit)))
    (dolist (d list list)
      (unless (and (fixnump d) (<= 0 d))
        (error 'type-error :datum d :expected-type '(integer 0 *))))))

;;; Stores the elements of the nested sequences CONTENTS, of depth the rank of
;;; ARRAY, into ARRAY in row-major order.
(defun %store-initial-contents (array dimensions contents)
  (let ((index 0))
    (labels ((walk (contents dimensions)
               (if (null dimensions)
                   (progn (%row-major-set array index contents) (setq index (+ index 1)))
                   (progn
                     (unless (and (sequencep contents) (= (length contents) (car dimensions)))
                       (error "The initial contents do not match the dimensions:" contents))
                     (dolist (item (%sequence-list contents)) (walk item (cdr dimensions)))))))
      (walk contents dimensions))))

(defun make-array (dimensions &key (element-type t) (initial-element nil initial-element-p)
                                   (initial-contents nil initial-contents-p)
                                   adjustable fill-pointer displaced-to (displaced-index-offset 0))
  "Makes an array of DIMENSIONS (CLHS, MAKE-ARRAY)."
  (let* ((dimensions (%check-dimensions dimensions))
         (total (%product dimensions))
         (kind (%element-kind element-type)))
    (when (and initial-element-p initial-contents-p)
      (error "MAKE-ARRAY takes INITIAL-ELEMENT or INITIAL-CONTENTS, not both."))
    ;; No object is of type NIL to be an initial element.
    (when (and initial-element-p (eq kind :nothing) (> total 0))
      (error 'type-error :datum initial-element :expected-type nil))
    (when (and fill-pointer (not (= (length dimensions) 1)))
      (error "Only a vector has a fill pointer:" dimensions))
    (when (and displaced-to (or initial-element-p initial-contents-p))
      (error "A displaced array takes no initial elements."))
    (let ((fill (cond ((null fill-pointer) nil)
                      ((eq fill-pointer t) total)
                      ((and (fixnump fill-pointer) (<= 0 fill-pointer total)) fill-pointer)
                      (t (%index-error fill-pointer (+ total 1))))))
      (cond (displaced-to
             (%check-array displaced-to)
             (unless (eq (%storage-kind displaced-to) kind)
               (error "The element type does not match that of the array displaced to:" element-type))
             (unless (and (fixnump displaced-index-offset) (<= 0 displaced-index-offset)
                          (<= (+ displaced-index-offset total) (array-total-size displaced-to)))
               (%index-error displaced-index-offset (- (+ (array-total-size displaced-to) 1) total)))
             (%make-header displaced-to displaced-index-offset fill dimensions t (and adjustable t)))
            (t (let* ((storage (%make-storage kind total
                                              (if initial-element-p initial-element (%default-element kind))))
                      (array (if (and (= (length dimensions) 1) (not adjustable) (not fill))
                                 storage
                                 (%make-header storage 0 fill dimensions nil (and adjustable t)))))
                 (when initial-contents-p
                   (%store-initial-contents array dimensions initial-contents))
                 array))))))

(defun make-string (size &key (initial-element (code-char 32)) (element-type 'character))
  "A simple string of SIZE characters, each INITIAL-ELEMENT."
  (make-array size :element-type 'character :initial-element initial-element))

(defun %make-octets (size initial-element)
  (%make-storage :octets size initial-element))

(defun vector (&rest objects)
  "A simple vector of OBJECTS."
  (let ((vector (%make-simple-vector (length objects))) (i 1))
    (dolist (object objects vector)
      (%object-set vector i object)
      (setq i (+ i 1)))))

(defun adjust-array (array new-dimensions &key (element-type nil element-type-p)
                                               (initial-element nil initial-element-p)
                                               (initial-contents nil initial-contents-p)
                                               (fill-pointer nil fill-pointer-p)
                                               displaced-to (displaced-index-offset 0))
  "ARRAY with NEW-DIMENSIONS: ARRAY itself, changed, when it is adjustable, and
otherwise a new array. Elements at subscripts valid in both keep their values
(CLHS, ADJUST-ARRAY)."
  (%check-array array)
  (let* ((dimensions (%check-dimensions new-dimensions))
         (kind (%storage-kind array))
         (old-dimensions (array-dimensions array)))
    (when (and element-type-p (not (eq (%element-kind element-type) kind)))
      (error "ADJUST-ARRAY cannot change the element type:" element-type))
    (unless (= (length dimensions) (length old-dimensions))
      (error "ADJUST-ARRAY cannot change the rank:" new-dimensions))
    (when (and fill-pointer (not (array-has-fill-pointer-p array)))
      (error "The array has no fill pointer:" array))
    (let ((new (make-array dimensions :element-type (array-element-type array)
                                      :fill-pointer (and (array-has-fill-pointer-p array)
                                                         ;; A fill pointer of NIL leaves it as it is
                                                         ;; (CLHS, ADJUST-ARRAY).
                                                         (cond ((or (not fill-pointer-p) (null fill-pointer))
                                                                (min (fill-pointer array) (car dimensions)))
                                                               ((eq fill-pointer t) (car dimensions))
                                                               (t fill-pointer)))
                                      :adjustable t
                                      :displaced-to displaced-to
                                      :displaced-index-offset displaced-index-offset)))
      (unless displaced-to
        (if initial-contents-p
            (%store-initial-contents new dimensions initial-contents)
            (progn
              (when initial-element-p
                (dotimes (i (array-total-size new)) (%row-major-set new i initial-element)))
              ;; An array of element type NIL has no elements to copy.
              (unless (eq kind :nothing)
                (%copy-common-elements array old-dimensions new dimensions)))))
      (if (adjustable-array-p array)
          (progn (dotimes (slot 7) (%object-set array slot (%header-ref new slot)))
                 array)
          (if (or (array-has-fill-pointer-p array) (/= (length dimensions) 1) displaced-to)
              (progn (%object-set new 6 nil) new)
              (let ((simple (make-array dimensions :element-type (array-element-type array))))
                (unless (eq kind :nothing)
                  (dotimes (i (car dimensions)) (%row-major-set simple i (%row-major-ref new i))))
                simple))))))

;;; Copies the elements of OLD at subscripts valid in both arrays to NEW.
(defun %copy-common-elements (old old-dimensions new new-dimensions)
  (let ((common (mapcar #'min old-dimensions new-dimensions)))
    (unless (member 0 common)
      (labels ((walk (axis old-index new-index old-dims new-dims common)
                 (if (null common)
                     (%row-major-set new new-index (%row-major-ref old old-index))
                     (dotimes (i (car common))
                       (walk (+ axis 1) (+ (* old-index (car old-dims)) i) (+ (* new-index (car new-dims)) i)
                             (cdr old-dims) (cdr new-dims) (cdr common))))))
        (walk 0 0 0 old-dimensions new-dimensions common)))))

;;; Bit arrays

;;; Applies FUNCTION, of two bits, to the bits of BIT-ARRAY-1 and BIT-ARRAY-2,
;;; into RESULT: a new array when it is NIL, BIT-ARRAY-1 when it is T, and
;;; otherwise a bit array of the same dimensions (CLHS, BIT-AND).
(defun %bit-operation (function bit-array-1 bit-array-2 result)
  (dolist (array (list bit-array-1 bit-array-2))
    (unless (and (arrayp array) (eq (%storage-kind array) :bits))
      (error 'type-error :datum array :expected-type '(array bit))))
  (unless (equal (array-dimensions bit-array-1) (array-dimensions bit-array-2))
    (error "Bit arrays of different dimensions:" (list bit-array-1 bit-array-2)))
  (let ((result (cond ((null result) (make-array (array-dimensions bit-array-1) :element-type 'bit))
                      ((eq result t) bit-array-1)
                      (t result))))
    (dotimes (i (array-total-size bit-array-1) result)
      (%row-major-set result i (funcall function (%row-major-ref bit-array-1 i) (%row-major-ref bit-array-2 i))))))

(defun bit-and (a b &optional result) (%bit-operation (lambda (x y) (logand x y)) a b result))
(defun bit-ior (a b &optional result) (%bit-operation (lambda (x y) (logior x y)) a b result))
(defun bit-xor (a b &optional result) (%bit-operation (lambda (x y) (logxor x y)) a b result))
(defun bit-eqv (a b &optional result) (%bit-operation (lambda (x y) (- 1 (logxor x y))) a b result))
(defun bit-nand (a b &optional result) (%bit-operation (lambda (x y) (- 1 (logand x y))) a b result))
(defun bit-nor (a b &optional result) (%bit-operation (lambda (x y) (- 1 (logior x y))) a b result))
(defun bit-andc1 (a b &optional result) (%bit-operation (lambda (x y) (logand (- 1 x) y)) a b result))
(defun bit-andc2 (a b &optional result) (%bit-operation (lambda (x y) (logand x (- 1 y))) a b result))
(defun bit-orc1 (a b &optional result) (%bit-operation (lambda (x y) (logior (- 1 x) y)) a b result))
(defun bit-orc2 (a b &optional result) (%bit-operation (lambda (x y) (logior x (- 1 y))) a b result))
(defun bit-not (bit-array &optional result)
  "The complement of each bit of BIT-ARRAY."
  (%bit-operation (lambda (x y) (- 1 x)) bit-array bit-array result))

;;; Sequences

;;; The elements of SEQUENCE as a new list, or the list itself.
(defun %sequence-list (sequence)
  (cond ((listp sequence) sequence)
        ((vectorp sequence)
         (let ((result nil))
           (do ((i (- (length sequence) 1) (- i 1)))
               ((< i 0) result)
             (push (%row-major-ref sequence i) result))))
        (t (error 'type-error :datum sequence :expected-type 'sequence))))

;;; A sequence of the type TYPE (LIST, VECTOR or STRING, or a sequence whose
;;; kind is taken: a simple vector of its element type) holding the elements of
;;; LIST.
(defun %list-sequence (list type)
  (cond ((or (eq type 'list) (listp type)) list)
        ((eq type 'string)
         (make-array (length list) :element-type 'character :initial-contents list))
        ((arrayp type)
         (make-array (length list) :element-type (array-element-type type) :initial-contents list))
        (t (make-array (length list) :initial-contents list))))

;;; Sequence types (CLHS 17.1, 15.1.2.1)

(defun upgraded-array-element-type (typespec &optional environment)
  "The element type of the most specialized array that can hold elements of
TYPESPEC (CLHS, UPGRADED-ARRAY-ELEMENT-TYPE)."
  (case (%element-kind typespec) (:nothing nil) (:string 'character) (:bits 'bit) (:octets '(unsigned-byte 8)) (t t)))

(defun %type-size (size)
  "The size of a type specifier, or NIL for *."
  (if (eq size '*) nil size))

(defun %sequence-type (type)
  "The kind of sequence that the type specifier TYPE denotes, :LIST, :CONS,
:NULL, :VECTOR, :STRING or :OCTETS, or NIL when it denotes none; and its size,
or NIL."
  (let* ((type (%expand-type (if (and (fboundp '%class-p) (%class-p type)) (%class-name type) type)))
         (name (if (consp type) (car type) type))
         (arguments (if (consp type) (cdr type) nil)))
    (case name
      ((list) (values :list nil))
      ((cons) (values :cons nil))
      ((null) (values :null nil))
      ((string simple-string base-string simple-base-string) (values :string (%type-size (car arguments))))
      ((bit-vector simple-bit-vector) (values :bits (%type-size (car arguments))))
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
           ((:octets :bits :vector) (and (vectorp sequence) (eq (%storage-kind sequence) kind))))
         (or (null size) (= size (length sequence))))))

(defun %make-sequence-of-type (list type)
  "A sequence of the sequence type TYPE holding the elements of LIST; a
TYPE-ERROR when TYPE denotes no sequence, or when its size or kind does not
admit LIST (CLHS 17.1). Of a type (OR ...) whose alternatives denote sequences
of one kind, the lists counting as one, the first alternative that admits LIST
gives the sequence; when they denote different kinds, no single element type
is determined, and a TYPE-ERROR is signaled."
  (let ((expanded (%expand-type type)))
    (when (and (consp expanded) (eq (car expanded) 'or))
      (let ((kinds (mapcar (lambda (alternative)
                             (let ((kind (%sequence-type alternative)))
                               (if (member kind '(:cons :null)) :list kind)))
                           (cdr expanded))))
        (when (or (member nil kinds) (some (lambda (kind) (not (eq kind (car kinds)))) kinds))
          (error 'type-error :datum list :expected-type type)))
      (dolist (alternative (cdr expanded) (error 'type-error :datum list :expected-type type))
        (multiple-value-bind (kind size) (%sequence-type alternative)
          (when (and kind
                     (or (null size) (= size (length list)))
                     (not (and (eq kind :cons) (null list)))
                     (not (and (eq kind :null) list)))
            (return-from %make-sequence-of-type (%make-sequence-of-type list alternative)))))))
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
      ((:bits) (make-array (length list) :element-type 'bit :initial-contents list))
      ((:nothing) (make-array (length list) :element-type nil :initial-contents list))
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

(defun %proper-list-p (object)
  "Whether OBJECT is a list that ends in NIL."
  (do ((tail object (cdr tail)))
      ((atom tail) (null tail))))

(defun length (sequence)
  "The number of elements of SEQUENCE, a proper sequence: a dotted list signals
a TYPE-ERROR (CLHS, LENGTH)."
  (if (listp sequence)
      (do ((tail sequence (cdr tail)) (count 0 (+ count 1)))
          ((atom tail)
           (when tail (error 'type-error :datum sequence :expected-type '(and list (satisfies %proper-list-p))))
           count))
      (cond ((%simple-1d-p sequence) (%object-ref sequence 0))
            ((vectorp sequence) (or (%header-ref sequence 2) (%header-ref sequence 4)))
            (t (error 'type-error :datum sequence :expected-type 'sequence)))))

(defun elt (sequence index)
  "The element of SEQUENCE at INDEX, which must be below its length."
  (%check-elt-index sequence index)
  (if (listp sequence) (nth index sequence) (%row-major-ref sequence index)))
(defun %check-elt-index (sequence index)
  (let ((length (length sequence)))
    (unless (and (fixnump index) (<= 0 index) (< index length)) (%index-error index length))))
(%set-setf-expander 'elt
                    (lambda (arguments value) `(%set-elt ,@arguments ,value)))
(defun %set-elt (sequence index value)
  (%check-elt-index sequence index)
  (if (listp sequence) (setf (nth index sequence) value) (%row-major-set sequence index value)))

(defun reverse (sequence) (%list-sequence (revappend (%sequence-list sequence) nil) sequence))
(defun nreverse (sequence)
  "SEQUENCE reversed: a vector in place, so that it keeps its type, fill
pointer and adjustability; a list as REVERSE does."
  (if (vectorp sequence)
      (let ((length (length sequence)))
        (dotimes (index (floor length 2) sequence)
          (let* ((other (- length index 1)) (element (aref sequence index)))
            (setf (aref sequence index) (aref sequence other))
            (setf (aref sequence other) element))))
      (reverse sequence)))

(defun %check-bounds (start end length)
  "Signals a TYPE-ERROR unless START and END are bounding indices of a sequence
of LENGTH elements (CLHS 17.1.1)."
  (unless (and (integerp start) (<= 0 start length))
    (error 'type-error :datum start :expected-type (list 'integer 0 length)))
  (unless (and (integerp end) (<= start end length))
    (error 'type-error :datum end :expected-type (list 'integer start length))))

(defun subseq (sequence start &optional end)
  "The elements of SEQUENCE from START to END, in a new sequence of the same
kind. Of a vector, only the elements from START to END are read."
  (if (listp sequence)
      (let* ((list sequence)
             (end (or end (length list)))
             (result nil))
        (%check-bounds start end (length list))
        (do ((tail (nthcdr start list) (cdr tail))
             (i start (+ i 1)))
            ((>= i end))
          (push (car tail) result))
        (%list-sequence (nreverse result) sequence))
      (let* ((length (length sequence))
             (end (or end length))
             (result nil))
        (%check-bounds start end length)
        (do ((i start (+ i 1))) ((>= i end)) (push (aref sequence i) result))
        (%list-sequence (nreverse result) sequence))))

(defun %set-subseq (sequence start end new-subsequence)
  (replace sequence new-subsequence :start1 start :end1 end)
  new-subsequence)
(%set-setf-expander 'subseq
                    (lambda (arguments value)
                      `(%set-subseq ,(first arguments) ,(second arguments) ,(third arguments) ,value)))

(defun copy-seq (sequence) (subseq sequence 0))

(defun concatenate (result-type &rest sequences)
  (%make-sequence-of-type (apply #'append (mapcar (lambda (s) (copy-list (%sequence-list s))) sequences))
                  result-type))

(defun coerce (object result-type)
  "OBJECT converted to RESULT-TYPE: a sequence type, CHARACTER, a float type,
COMPLEX, FUNCTION or T; OBJECT itself when it is of RESULT-TYPE (CLHS, COERCE)."
  (let* ((type-argument result-type)
         (result-type (if (and (fboundp '%class-p) (%class-p result-type)) (%class-name result-type) result-type))
         (type (%expand-type result-type))
         (name (if (consp type) (car type) type)))
    (cond ((eq name t) object)
          ;; An object already of the type is itself the result.
          ((and (not (eq name 'function)) (typep object type-argument)) object)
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
RESULT-SEQUENCE. A fill pointer of RESULT-SEQUENCE is ignored in counting its
elements, and is set afterwards to the number of elements stored (CLHS,
MAP-INTO)."
  (let* ((lists (mapcar #'%sequence-list sequences))
         (fill-pointer-p (and (vectorp result-sequence) (array-has-fill-pointer-p result-sequence)))
         (count (if fill-pointer-p (array-dimension result-sequence 0) (length result-sequence)))
         (index 0))
    (loop (when (or (>= index count) (%any-empty lists)) (return))
          (if (vectorp result-sequence)
              (setf (aref result-sequence index) (apply function (%cars lists)))
              (setf (elt result-sequence index) (apply function (%cars lists))))
          (setq lists (%cdrs lists) index (+ index 1)))
    (when fill-pointer-p (setf (fill-pointer result-sequence) index))
    result-sequence))

(defun make-sequence (result-type size &key (initial-element nil initial-element-p))
  "A sequence of RESULT-TYPE of SIZE elements, each INITIAL-ELEMENT (CLHS,
MAKE-SEQUENCE)."
  (let ((kind (%sequence-type result-type)))
    (%make-sequence-of-type
     (make-list size :initial-element (cond (initial-element-p initial-element)
                                             ((eq kind :string) (code-char 32))
                                             ((member kind '(:octets :bits)) 0)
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
    (%check-bounds start end (length sequence))
    (do ((i start (+ i 1))) ((>= i end) sequence) (setf (elt sequence i) item))))

(defun replace (sequence-1 sequence-2 &key (start1 0) end1 (start2 0) end2)
  "Copies the elements of SEQUENCE-2 from START2 to END2 into SEQUENCE-1 from
START1 to END1, as if from a copy when the two are the same (CLHS, REPLACE)."
  (when (eq sequence-1 sequence-2)
    (setq sequence-2 (subseq sequence-2 start2 end2))
    (setq end2 nil)
    (setq start2 0))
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
  (%make-sequence-of-type (%merge-lists (%sequence-list sequence-1) (%sequence-list sequence-2) predicate key)
                          result-type))

;;; Strings

(defun string (designator)
  (cond ((stringp designator) designator)
        ((symbolp designator) (symbol-name designator))
        ((characterp designator) (make-string 1 :initial-element designator))
        (t (error 'type-error :datum designator :expected-type '(or string symbol character)))))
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
  "True when A and B are structurally similar: conses, strings and bit vectors
by their elements, other objects by EQL (CLHS, EQUAL)."
  (cond ((eql a b) t)
        ((and (consp a) (consp b)) (and (equal (car a) (car b)) (equal (cdr a) (cdr b))))
        ((and (stringp a) (stringp b)) (string= a b))
        ((and (bit-vector-p a) (bit-vector-p b)) (and (= (length a) (length b)) (every #'eql a b)))
        ;; Pathnames, by their components (CLHS, EQUAL).
        ((and (eq (%structure-type a) 'pathname) (eq (%structure-type b) 'pathname))
         (dotimes (index 6 t)
           (unless (equal (%structure-ref a index) (%structure-ref b index)) (return nil))))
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
        ;; Arrays of the same dimensions, element by element (CLHS, EQUALP).
        ((and (arrayp a) (arrayp b))
         (and (equal (array-dimensions a) (array-dimensions b))
              (dotimes (index (array-total-size a) t)
                (unless (equalp (row-major-aref a index) (row-major-aref b index)) (return nil)))))
        ((and (hash-table-p a) (hash-table-p b))
         (and (= (hash-table-count a) (hash-table-count b))
              (eq (hash-table-test a) (hash-table-test b))
              (block compare
                (maphash (lambda (key value)
                           (multiple-value-bind (other found) (gethash key b)
                             (unless (and found (equalp value other)) (return-from compare nil))))
                         a)
                t)))
        ;; Pathnames, by their components.
        ((and (eq (%structure-type a) 'pathname) (eq (%structure-type b) 'pathname))
         (dotimes (index 6 t)
           (unless (equalp (%structure-ref a index) (%structure-ref b index)) (return nil))))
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
  "A hash of the characters of STRING. A simple string, such as the name of a
symbol, is read by the primitives of fixnums and of raw data directly: this is
the path of every lookup of a symbol in a hash table."
  (if (%character-string-p string)
      (let ((hash 0) (count (%object-ref string 0)) (index 0))
        (loop (when (%fixnum-equal index count) (return hash))
              (setq hash (%fixnum-logand (%fixnum-add (%fixnum-mul hash 31) (%raw-ref32 string index))
                                         1073741823))
              (setq index (%fixnum-add index 1))))
      (let ((hash 0))
        (dotimes (i (length string) hash)
          (setq hash (logand (+ (* hash 31) (char-code (char string i))) 1073741823))))))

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
(defun %check-hash-table (object)
  (unless (hash-table-p object) (error 'type-error :datum object :expected-type 'hash-table))
  object)
(defun hash-table-test (table) (%structure-ref (%check-hash-table table) 0))
(defun hash-table-count (table) (%structure-ref (%check-hash-table table) 1))

(defun %bucket-index (table key)
  "The index of the bucket of KEY in TABLE. The hash and the number of buckets
are fixnums, not negative, so their remainder is taken by the primitive."
  (%fixnum-remainder (%hash key (%structure-ref table 0) 4) (%object-ref (%structure-ref table 2) 0)))
(defun %hash-pair (table key)
  "The pair of KEY in TABLE, or NIL. A table of EQ compares by the primitive."
  (let ((bucket (svref (%structure-ref table 2) (%bucket-index table key)))
        (test (%structure-ref table 0)))
    (if (eq test 'eq)
        (loop (when (null bucket) (return nil))
              (when (eq (car (car bucket)) key) (return (car bucket)))
              (setq bucket (cdr bucket)))
        (assoc key bucket :test (symbol-function test)))))

(defun gethash (key table &optional default)
  "The value of KEY in TABLE, and whether it was found."
  (let ((pair (%hash-pair (%check-hash-table table) key)))
    (if pair (values (cdr pair) t) (values default nil))))
(defun %set-gethash (key table value)
  (let ((pair (%hash-pair (%check-hash-table table) key)))
    (if pair
        (setf (cdr pair) value)
        (let ((buckets (%structure-ref table 2)) (index (%bucket-index table key)))
          (setf (svref buckets index) (cons (cons key value) (svref buckets index)))
          (%structure-set table 1 (+ (hash-table-count table) 1))
          (when (> (hash-table-count table) (* 2 (length buckets))) (%rehash table))
          value))))
(%set-setf-expander 'gethash
                    (lambda (arguments value)
                      ;; A default is evaluated, after the key and the table,
                      ;; and ignored (CLHS, GETHASH).
                      (if (cddr arguments)
                          (let ((key (gensym "KEY")) (table (gensym "TABLE")))
                            `(let* ((,key ,(first arguments)) (,table ,(second arguments)))
                               ,(third arguments)
                               (%set-gethash ,key ,table ,value)))
                          `(%set-gethash ,(first arguments) ,(second arguments) ,value))))

(defun %rehash (table)
  (let ((pairs nil))
    (maphash (lambda (key value) (push (cons key value) pairs)) table)
    (%structure-set table 2 (make-array (* 4 (length (%structure-ref table 2))) :initial-element nil))
    (%structure-set table 1 0)
    (dolist (pair pairs) (%set-gethash (car pair) table (cdr pair)))))

(defun remhash (key table)
  (let* ((buckets (%structure-ref (%check-hash-table table) 2))
         (index (%bucket-index table key))
         (pair (%hash-pair table key)))
    (when pair
      (setf (svref buckets index) (remove pair (svref buckets index) :test #'eq))
      (%structure-set table 1 (- (hash-table-count table) 1))
      t)))
(defun clrhash (table)
  (fill (%structure-ref (%check-hash-table table) 2) nil)
  (%structure-set table 1 0)
  table)
(defun maphash (function table)
  (let ((buckets (%structure-ref (%check-hash-table table) 2)))
    (dotimes (i (length buckets) nil)
      (dolist (pair (copy-list (svref buckets i)))
        (funcall function (car pair) (cdr pair))))))
