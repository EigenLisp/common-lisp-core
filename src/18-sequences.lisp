;;;; 18-sequences.lisp
;;;; The functions of conses, sequences, strings and characters with the lambda
;;;; lists and semantics of the standard (CLHS 13, 14, 16 and 17).
;;;;
;;;; Copyright (c) 2026 The EigenLisp Contributors. MIT License.
;;;;
;;;; 04-sequences.lisp defines the functions that the compiler of Core needs
;;;; while Core is booted, with the keyword arguments it uses. This file,
;;;; loaded last, redefines them with every argument the standard gives them,
;;;; :TEST-NOT, :START, :END, :FROM-END and :COUNT among them, and defines
;;;; the rest. Every function that takes :TEST and :TEST-NOT follows CLHS
;;;; 17.2.1: the two together are an error; the test receives the item and the
;;;; key of an element, in that order.

;;; Tests and bounds

(defun %two-argument-test (test test-not)
  "The function of two arguments that the arguments TEST and TEST-NOT of a
function of the standard designate; EQL by default."
  (cond ((and test test-not) (error "Both :TEST and :TEST-NOT are given."))
        (test-not (let ((f (%designated-function test-not))) (lambda (a b) (not (funcall f a b)))))
        (test (%designated-function test))
        (t #'eql)))

(defun %designated-function (designator)
  (if (functionp designator) designator (symbol-function designator)))

(defun %item-predicate (item test test-not)
  "The predicate of the key of an element that TEST or TEST-NOT with ITEM make."
  (let ((test (%two-argument-test test test-not)))
    (lambda (x) (funcall test item x))))

(defun %if-not (predicate)
  (let ((f (%designated-function predicate))) (lambda (x) (not (funcall f x)))))

(defun %end (sequence start end)
  "END of SEQUENCE, NIL meaning its length, after checking that START and END
bound it (CLHS 17.1.1)."
  (let ((length (length sequence)))
    (unless (and (integerp start) (<= 0 start length))
      (error 'type-error :datum start :expected-type (list 'integer 0 length)))
    (let ((end (or end length)))
      (unless (and (integerp end) (<= start end length))
        (error 'type-error :datum end :expected-type (list 'or 'null (list 'integer start length))))
      end)))

(defun %check-list (object)
  (unless (listp object) (error 'type-error :datum object :expected-type 'list))
  object)

;;; The indices of the elements of SEQUENCE from START to END whose keys
;;; satisfy PREDICATE: all of them, or the first COUNT, or with FROM-END the
;;; last COUNT; in increasing order.
(defun %matching-indices (predicate sequence start end count from-end key)
  "The indices, in increasing order, of the elements of SEQUENCE from START to
END whose keys satisfy PREDICATE; with COUNT, the first COUNT of them, or with
FROM-END the last. With FROM-END, the elements are tested from the last to the
first, so that KEY and PREDICATE see them in that order."
  (let ((end (%end sequence start end)) (key (and key (%designated-function key)))
        (elements nil) (indices nil) (i 0))
    (dolist (x (%sequence-list sequence))
      (when (>= i end) (return))
      (when (>= i start) (push (cons i x) elements))
      (setq i (+ i 1)))
    ;; ELEMENTS is now from the last to the first.
    (dolist (element (if from-end elements (nreverse elements)))
      (when (funcall predicate (%key key (cdr element))) (push (car element) indices)))
    (setq indices (if from-end indices (nreverse indices)))
    (cond ((null count) indices)
          ((<= count 0) nil)
          (from-end (last indices count))
          (t (subseq indices 0 (min count (length indices)))))))

(defun %first-match (predicate sequence start end from-end key)
  "The index of the first, or with FROM-END the last, element of SEQUENCE from
START to END whose key satisfies PREDICATE, and the element; NIL when none."
  (let ((end (%end sequence start end)) (key (and key (%designated-function key)))
        (found nil) (element nil) (i 0))
    (dolist (x (%sequence-list sequence))
      (when (>= i end) (return))
      (when (and (>= i start) (funcall predicate (%key key x)))
        (setq found i element x)
        (unless from-end (return)))
      (setq i (+ i 1)))
    (values found element)))

;;; Searching

(defun position-if (predicate sequence &key from-end (start 0) end key)
  "The index of the first element of SEQUENCE whose key satisfies PREDICATE."
  (values (%first-match (%designated-function predicate) sequence start end from-end key)))
(defun position-if-not (predicate sequence &key from-end (start 0) end key)
  (values (%first-match (%if-not predicate) sequence start end from-end key)))
(defun position (item sequence &key from-end test test-not (start 0) end key)
  (values (%first-match (%item-predicate item test test-not) sequence start end from-end key)))

(defun find-if (predicate sequence &key from-end (start 0) end key)
  "The first element of SEQUENCE whose key satisfies PREDICATE."
  (nth-value 1 (%first-match (%designated-function predicate) sequence start end from-end key)))
(defun find-if-not (predicate sequence &key from-end (start 0) end key)
  (nth-value 1 (%first-match (%if-not predicate) sequence start end from-end key)))
(defun find (item sequence &key from-end test test-not (start 0) end key)
  (nth-value 1 (%first-match (%item-predicate item test test-not) sequence start end from-end key)))

(defun count-if (predicate sequence &key from-end (start 0) end key)
  "The number of elements of SEQUENCE whose keys satisfy PREDICATE."
  (length (%matching-indices (%designated-function predicate) sequence start end nil from-end key)))
(defun count-if-not (predicate sequence &key from-end (start 0) end key)
  (length (%matching-indices (%if-not predicate) sequence start end nil from-end key)))
(defun count (item sequence &key from-end (start 0) end key test test-not)
  (length (%matching-indices (%item-predicate item test test-not) sequence start end nil from-end key)))

(defun mismatch (sequence-1 sequence-2 &key from-end test test-not key (start1 0) end1 (start2 0) end2)
  "The index in SEQUENCE-1 of the first, or with FROM-END the last, position at
which the bounded sequences differ, or NIL when they match."
  (let* ((test (%two-argument-test test test-not))
         (key (and key (%designated-function key)))
         (end1 (%end sequence-1 start1 end1)) (end2 (%end sequence-2 start2 end2))
         (a (subseq (coerce sequence-1 'simple-vector) start1 end1))
         (b (subseq (coerce sequence-2 'simple-vector) start2 end2))
         (la (length a)) (lb (length b)))
    (if from-end
        (do ((i (- la 1) (- i 1)) (j (- lb 1) (- j 1)))
            ((or (< i 0) (< j 0)) (if (= la lb) nil (+ start1 i 1)))
          (unless (funcall test (%key key (svref a i)) (%key key (svref b j))) (return (+ start1 i 1))))
        (do ((i 0 (+ i 1)))
            ((or (>= i la) (>= i lb)) (if (= la lb) nil (+ start1 i)))
          (unless (funcall test (%key key (svref a i)) (%key key (svref b i))) (return (+ start1 i)))))))

;;; Removing and substituting

;;; A sequence of the kind of SEQUENCE: its elements, with those at the sorted
;;; INDICES removed, or, when REPLACE is given, replaced by its value.
(defun %rebuild (sequence indices &optional (replace nil replace-p) new)
  (let ((result nil) (i 0))
    (dolist (x (%sequence-list sequence))
      (if (and indices (= i (car indices)))
          (progn (pop indices) (when replace-p (push new result)))
          (push x result))
      (setq i (+ i 1)))
    (if (listp sequence) (nreverse result) (%list-sequence (nreverse result) sequence))))

(defun remove-if (predicate sequence &key from-end (start 0) end count key)
  "SEQUENCE without the elements whose keys satisfy PREDICATE."
  (%rebuild sequence (%matching-indices (%designated-function predicate) sequence start end count from-end key)))
(defun remove-if-not (predicate sequence &key from-end (start 0) end count key)
  (%rebuild sequence (%matching-indices (%if-not predicate) sequence start end count from-end key)))
(defun remove (item sequence &key from-end test test-not (start 0) end count key)
  (%rebuild sequence (%matching-indices (%item-predicate item test test-not) sequence start end count from-end key)))
(defun delete-if (predicate sequence &rest options) (apply #'remove-if predicate sequence options))
(defun delete-if-not (predicate sequence &rest options) (apply #'remove-if-not predicate sequence options))
(defun delete (item sequence &rest options) (apply #'remove item sequence options))

(defun substitute-if (new predicate sequence &key from-end (start 0) end count key)
  "SEQUENCE with NEW in place of the elements whose keys satisfy PREDICATE."
  (%rebuild sequence (%matching-indices (%designated-function predicate) sequence start end count from-end key)
            t new))
(defun substitute-if-not (new predicate sequence &key from-end (start 0) end count key)
  (%rebuild sequence (%matching-indices (%if-not predicate) sequence start end count from-end key) t new))
(defun substitute (new old sequence &key from-end test test-not (start 0) end count key)
  (%rebuild sequence (%matching-indices (%item-predicate old test test-not) sequence start end count from-end key)
            t new))

;;; The destructive substitutions change SEQUENCE itself (CLHS, NSUBSTITUTE).
(defun %nsubstitute (new predicate sequence start end count from-end key)
  (dolist (i (%matching-indices predicate sequence start end count from-end key) sequence)
    (if (listp sequence) (setf (car (nthcdr i sequence)) new) (%row-major-set sequence i new))))
(defun nsubstitute-if (new predicate sequence &key from-end (start 0) end count key)
  (%nsubstitute new (%designated-function predicate) sequence start end count from-end key))
(defun nsubstitute-if-not (new predicate sequence &key from-end (start 0) end count key)
  (%nsubstitute new (%if-not predicate) sequence start end count from-end key))
(defun nsubstitute (new old sequence &key from-end test test-not (start 0) end count key)
  (%nsubstitute new (%item-predicate old test test-not) sequence start end count from-end key))

(defun remove-duplicates (sequence &key from-end test test-not (start 0) end key)
  "SEQUENCE without the elements from START to END that are duplicated by a
later one, or with FROM-END by an earlier one."
  (let* ((test (%two-argument-test test test-not))
         (key (and key (%designated-function key)))
         (end (%end sequence start end))
         (elements (subseq (%sequence-list sequence) start end))
         (keys (mapcar (lambda (x) (%key key x)) elements))
         (indices nil) (i start))
    (do ((rest keys (cdr rest)) (seen nil)) ((null rest))
      (if from-end
          (when (member (car rest) seen :test (lambda (a b) (funcall test b a))) (push i indices))
          (when (member (car rest) (cdr rest) :test test) (push i indices)))
      (push (car rest) seen)
      (setq i (+ i 1)))
    (%rebuild sequence (nreverse indices))))
(defun delete-duplicates (sequence &rest options) (apply #'remove-duplicates sequence options))

;;; Lists

(defun member (item list &key key test test-not)
  "The tail of LIST whose first element's key satisfies the test with ITEM."
  (let ((test (%two-argument-test test test-not)) (key (and key (%designated-function key))))
    (do ((tail (%check-list list) (cdr tail)))
        ((atom tail) nil)
      (when (funcall test item (%key key (car tail))) (return tail)))))
(defun member-if (predicate list &key key)
  (let ((predicate (%designated-function predicate)) (key (and key (%designated-function key))))
    (do ((tail (%check-list list) (cdr tail)))
        ((atom tail)
         ;; A dotted list is not a list for MEMBER-IF (CLHS, MEMBER).
         (when tail (error 'type-error :datum list :expected-type '(and list (satisfies %proper-list-p))))
         nil)
      (when (funcall predicate (%key key (car tail))) (return tail)))))
(defun member-if-not (predicate list &key key)
  (member-if (%if-not predicate) list :key key))

(defun %assoc-by (predicate alist key reverse)
  (let ((key (and key (%designated-function key))))
    (dolist (pair (%check-list alist) nil)
      (when (and pair (funcall predicate (%key key (if reverse (cdr pair) (car pair))))) (return pair)))))
(defun assoc (item alist &key key test test-not)
  "The first pair of ALIST whose car's key satisfies the test with ITEM."
  (%assoc-by (%item-predicate item test test-not) alist key nil))
(defun assoc-if (predicate alist &key key) (%assoc-by (%designated-function predicate) alist key nil))
(defun assoc-if-not (predicate alist &key key) (%assoc-by (%if-not predicate) alist key nil))
(defun rassoc (item alist &key key test test-not) (%assoc-by (%item-predicate item test test-not) alist key t))
(defun rassoc-if (predicate alist &key key) (%assoc-by (%designated-function predicate) alist key t))
(defun rassoc-if-not (predicate alist &key key) (%assoc-by (%if-not predicate) alist key t))

(defun copy-alist (alist)
  "A copy of ALIST and of each of its pairs."
  (mapcar (lambda (pair) (if (consp pair) (cons (car pair) (cdr pair)) pair)) (%check-list alist)))

(defun ldiff (list object)
  "A copy of the elements of LIST before its tail OBJECT."
  (let ((result nil))
    (do ((tail (%check-list list) (cdr tail)))
        ((or (atom tail) (eql tail object))
         (let ((copy (nreverse result)))
           (if (and (atom tail) (not (eql tail object)) copy)
               (progn (setf (cdr (last copy)) tail) copy)
               copy)))
      (push (car tail) result))))

(defun tailp (object list)
  "Whether OBJECT is a tail of LIST, the final atom included."
  (do ((tail (%check-list list) (cdr tail)))
      ((atom tail) (eql tail object))
    (when (eql tail object) (return t))))

(defun mapcon (function list &rest lists)
  "NCONC of the results of FUNCTION on the successive tails of the lists."
  (apply #'nconc (apply #'maplist function list lists)))

(defun get-properties (plist indicator-list)
  "The first indicator of PLIST in INDICATOR-LIST, its value and the tail of
PLIST that begins with it; NIL, NIL and NIL when there is none. INDICATOR-LIST
must be a proper list."
  (do ((tail indicator-list (cdr tail)))
      ((atom tail)
       (when tail (error 'type-error :datum indicator-list :expected-type '(and list (satisfies %proper-list-p))))))
  (do ((tail plist (cddr tail)))
      ((null tail) (values nil nil nil))
    (when (member (car tail) indicator-list :test #'eq)
      (return (values (car tail) (cadr tail) tail)))))

(defun %remf (plist indicator)
  "PLIST without the property INDICATOR, and whether it was there."
  (cond ((null plist) (values nil nil))
        ((eq (car plist) indicator) (values (cddr plist) t))
        (t (do ((previous (cdr plist) (cddr previous)))
               ((null (cdr previous)) (values plist nil))
             (when (eq (cadr previous) indicator)
               (setf (cdr previous) (cdddr previous))
               (return (values plist t)))))))

(defmacro remf (place indicator &environment environment)
  "Removes the property INDICATOR from the property list in PLACE; true when it
was there. The subforms of PLACE are evaluated once, then INDICATOR, and then
the place is read (CLHS 5.1.3)."
  (multiple-value-bind (temporaries forms stores setter getter) (get-setf-expansion place environment)
    (let ((key (gensym "INDICATOR")) (found (gensym "FOUND")))
      `(let* (,@(mapcar #'list temporaries forms) (,key ,indicator))
         (multiple-value-bind (,(car stores) ,found) (%remf ,getter ,key)
           ,setter
           ,found)))))

;;; Sets

(defun %member-by (item list test key)
  (dolist (x list nil)
    (when (funcall test item (%key key x)) (return t))))

(defun adjoin (item list &key key test test-not)
  "LIST, or ITEM consed onto it when no element of LIST matches it."
  (let ((key (and key (%designated-function key))))
    (if (%member-by (%key key item) (%check-list list) (%two-argument-test test test-not) key)
        list
        (cons item list))))

(defun union (list-1 list-2 &key key test test-not)
  (let ((test (%two-argument-test test test-not)) (key (and key (%designated-function key)))
        (result (copy-list (%check-list list-2))))
    (dolist (item (%check-list list-1) result)
      (unless (%member-by (%key key item) list-2 test key) (push item result)))))
(defun nunion (list-1 list-2 &rest options) (apply #'union list-1 list-2 options))

(defun intersection (list-1 list-2 &key key test test-not)
  (let ((test (%two-argument-test test test-not)) (key (and key (%designated-function key))) (result nil))
    (%check-list list-2)
    (dolist (item (%check-list list-1) (nreverse result))
      (when (%member-by (%key key item) list-2 test key) (push item result)))))
(defun nintersection (list-1 list-2 &rest options) (apply #'intersection list-1 list-2 options))

(defun set-difference (list-1 list-2 &key key test test-not)
  (let ((test (%two-argument-test test test-not)) (key (and key (%designated-function key))) (result nil))
    (%check-list list-2)
    (dolist (item (%check-list list-1) (nreverse result))
      (unless (%member-by (%key key item) list-2 test key) (push item result)))))
(defun nset-difference (list-1 list-2 &rest options) (apply #'set-difference list-1 list-2 options))

(defun set-exclusive-or (list-1 list-2 &key key test test-not)
  "The elements of each list that match no element of the other."
  (let ((test (%two-argument-test test test-not)) (key (and key (%designated-function key))) (result nil))
    (%check-list list-1) (%check-list list-2)
    (dolist (item list-1)
      (unless (%member-by (%key key item) list-2 test key) (push item result)))
    (dolist (item list-2 (nreverse result))
      (unless (%member-by (%key key item) list-1 (lambda (a b) (funcall test b a)) key) (push item result)))))
(defun nset-exclusive-or (list-1 list-2 &rest options) (apply #'set-exclusive-or list-1 list-2 options))

(defun subsetp (list-1 list-2 &key key test test-not)
  (let ((test (%two-argument-test test test-not)) (key (and key (%designated-function key))))
    (%check-list list-2)
    (dolist (item (%check-list list-1) t)
      (unless (%member-by (%key key item) list-2 test key) (return nil)))))

;;; Trees

(defun tree-equal (tree-1 tree-2 &key test test-not)
  "Whether the trees have the same shape and their leaves satisfy the test."
  (let ((test (%two-argument-test test test-not)))
    (labels ((walk (a b)
               (cond ((and (consp a) (consp b)) (and (walk (car a) (car b)) (walk (cdr a) (cdr b))))
                     ((or (consp a) (consp b)) nil)
                     (t (and (funcall test a b) t)))))
      (walk tree-1 tree-2))))

;;; TREE with NEW in place of each subtree whose key satisfies PREDICATE; the
;;; parts of TREE that do not change are shared.
(defun %subst-by (new predicate tree key)
  (let ((key (and key (%designated-function key))))
    (labels ((walk (x)
               (cond ((funcall predicate (%key key x)) new)
                     ((atom x) x)
                     (t (let ((a (walk (car x))) (d (walk (cdr x))))
                          (if (and (eq a (car x)) (eq d (cdr x))) x (cons a d)))))))
      (walk tree))))

(defun subst (new old tree &key key test test-not)
  (%subst-by new (%item-predicate old test test-not) tree key))
(defun subst-if (new predicate tree &key key) (%subst-by new (%designated-function predicate) tree key))
(defun subst-if-not (new predicate tree &key key) (%subst-by new (%if-not predicate) tree key))
(defun nsubst (new old tree &rest options) (apply #'subst new old tree options))
(defun nsubst-if (new predicate tree &rest options) (apply #'subst-if new predicate tree options))
(defun nsubst-if-not (new predicate tree &rest options) (apply #'subst-if-not new predicate tree options))

(defun sublis (alist tree &key key test test-not)
  "TREE with each subtree whose key matches the car of a pair of ALIST
replaced by the cdr of that pair."
  (let ((test (%two-argument-test test test-not)) (key (and key (%designated-function key))))
    (labels ((walk (x)
               (let ((pair (dolist (p alist nil)
                             ;; As ASSOC of the key of the subtree in ALIST: that
                             ;; key is the first argument of the test.
                             (when (and p (funcall test (%key key x) (car p))) (return p)))))
                 (cond (pair (cdr pair))
                       ((atom x) x)
                       (t (let ((a (walk (car x))) (d (walk (cdr x))))
                            (if (and (eq a (car x)) (eq d (cdr x))) x (cons a d))))))))
      (walk tree))))
(defun nsublis (alist tree &rest options) (apply #'sublis alist tree options))

;;; Lists: counts checked as the standard requires (CLHS, LAST, NTHCDR, BUTLAST,
;;; ENDP).

(defun %check-count (n)
  "N, a non-negative integer; a TYPE-ERROR otherwise."
  (unless (and (integerp n) (>= n 0)) (error 'type-error :datum n :expected-type '(integer 0 *)))
  n)

(defun endp (object)
  "True when the list OBJECT is empty; a TYPE-ERROR when OBJECT is not a list."
  (cond ((null object) t)
        ((consp object) nil)
        (t (error 'type-error :datum object :expected-type 'list))))

(defun nthcdr (n list)
  "The tail of LIST after N conses."
  (%check-count n)
  (dotimes (i n list)
    (when (null list) (return nil))
    (setq list (cdr list))))

(defun last (list &optional (n 1))
  "The last N conses of LIST."
  (%check-count n)
  (let ((length (do ((tail list (cdr tail)) (count 0 (+ count 1))) ((atom tail) count))))
    (nthcdr (max 0 (- length n)) list)))

(defun butlast (list &optional (n 1))
  "A copy of LIST without its last N elements."
  (%check-count n)
  (%check-list list)
  ;; The conses are copied one by one, so that a dotted list is accepted.
  (let ((length (do ((tail list (cdr tail)) (count 0 (+ count 1))) ((atom tail) count)))
        (result nil))
    (dotimes (index (- length n) (nreverse result))
      (push (car list) result)
      (setq list (cdr list)))))

(defun nbutlast (list &optional (n 1))
  "LIST without its last N elements, changed in place."
  (%check-count n)
  (%check-list list)
  (let ((length (do ((tail list (cdr tail)) (count 0 (+ count 1))) ((atom tail) count))))
    (if (<= length n)
        nil
        (progn (setf (cdr (nthcdr (- length n 1) list)) nil) list))))

;;; Functions

(defun complement (function)
  "The function that returns the negation of FUNCTION's result."
  (let ((function (%designated-function function)))
    (lambda (&rest arguments) (not (apply function arguments)))))
(defun constantly (value)
  "A function of any arguments that returns VALUE."
  (lambda (&rest arguments) (declare (ignore arguments)) value))

;;; Accessors: the compositions of CAR and CDR to depth four, and FOURTH to
;;; TENTH, with their places.

(defun %cxr-function (path)
  "The composition of CAR and CDR that PATH, a string of A and D read from the
right, names."
  (let ((steps (reverse (coerce path 'list))))
    (lambda (object)
      (dolist (step steps object)
        (setq object (if (char= step #\A) (car object) (cdr object)))))))

(dolist (path '("AAA" "AAD" "ADA" "ADD" "DAA" "DAD" "DDA" "DDD"
                "AAAA" "AAAD" "AADA" "AADD" "ADAA" "ADAD" "ADDA" "ADDD"
                "DAAA" "DAAD" "DADA" "DADD" "DDAA" "DDAD" "DDDA" "DDDD"))
  (let ((name (intern (concatenate 'string "C" path "R") (find-package "COMMON-LISP")))
        (outer (if (char= (char path 0) #\A) '%set-car '%set-cdr))
        (inner (intern (concatenate 'string "C" (subseq path 1) "R") (find-package "COMMON-LISP"))))
    (unless (fboundp name) (fset name (%cxr-function path)))
    (%set-setf-expander name (let ((outer outer) (inner inner))
                               (lambda (arguments value) (list outer (list inner (car arguments)) value))))))

(defun sixth (list) (nth 5 list))
(defun seventh (list) (nth 6 list))
(defun eighth (list) (nth 7 list))
(defun ninth (list) (nth 8 list))
(defun tenth (list) (nth 9 list))
(let ((index 3))
  (dolist (name '(fourth fifth sixth seventh eighth ninth tenth))
    (%set-setf-expander name (let ((i index))
                               (lambda (arguments value) (list '%set-car (list 'nthcdr i (car arguments)) value))))
    (setq index (+ index 1))))

;;; Strings and characters

(defun string<= (a b &key (start1 0) end1 (start2 0) end2)
  (multiple-value-bind (c i) (%string-compare a b start1 end1 start2 end2 #'identity)
    (if (<= c 0) i nil)))
(defun string>= (a b &key (start1 0) end1 (start2 0) end2)
  (multiple-value-bind (c i) (%string-compare a b start1 end1 start2 end2 #'identity)
    (if (>= c 0) i nil)))
(defun string-not-equal (a b &key (start1 0) end1 (start2 0) end2)
  (multiple-value-bind (c i) (%string-compare a b start1 end1 start2 end2 #'char-upcase)
    (if (= c 0) nil i)))
(defun string-greaterp (a b &key (start1 0) end1 (start2 0) end2)
  (multiple-value-bind (c i) (%string-compare a b start1 end1 start2 end2 #'char-upcase)
    (if (= c 1) i nil)))
(defun string-not-greaterp (a b &key (start1 0) end1 (start2 0) end2)
  (multiple-value-bind (c i) (%string-compare a b start1 end1 start2 end2 #'char-upcase)
    (if (<= c 0) i nil)))
(defun string-not-lessp (a b &key (start1 0) end1 (start2 0) end2)
  (multiple-value-bind (c i) (%string-compare a b start1 end1 start2 end2 #'char-upcase)
    (if (>= c 0) i nil)))

(defun %nstring-case (function string start end)
  (let ((end (%end string start end)))
    (do ((i start (+ i 1))) ((>= i end) string)
      (setf (char string i) (funcall function (char string i))))))
(defun nstring-upcase (string &key (start 0) end) (%nstring-case #'char-upcase string start end))
(defun nstring-downcase (string &key (start 0) end) (%nstring-case #'char-downcase string start end))
(defun nstring-capitalize (string &key (start 0) end)
  (let ((end (%end string start end)) (in-word nil))
    (do ((i start (+ i 1))) ((>= i end) string)
      (let ((c (char string i)))
        (setf (char string i) (if in-word (char-downcase c) (char-upcase c)))
        (setq in-word (alphanumericp c))))))

;;; The copying case functions take :START and :END and change only that range
;;; of a fresh copy (CLHS, STRING-UPCASE).
(defun string-upcase (designator &key (start 0) end)
  "A copy of the string DESIGNATOR with its characters from START to END in upper case."
  (nstring-upcase (copy-seq (string designator)) :start start :end end))
(defun string-downcase (designator &key (start 0) end)
  "A copy of the string DESIGNATOR with its characters from START to END in lower case."
  (nstring-downcase (copy-seq (string designator)) :start start :end end))
(defun string-capitalize (designator &key (start 0) end)
  "A copy of the string DESIGNATOR with each word from START to END capitalized."
  (nstring-capitalize (copy-seq (string designator)) :start start :end end))

(defun char-not-equal (character &rest characters)
  "Whether no two of the characters are equal, case ignored."
  (let ((all (mapcar #'char-upcase (cons character characters))))
    (do ((rest all (cdr rest))) ((null rest) t)
      (when (member (car rest) (cdr rest)) (return nil)))))
(defun char-greaterp (character &rest characters)
  (%char-compare-all #'> (cons character characters) #'char-upcase))
(defun char-not-greaterp (character &rest characters)
  (%char-compare-all #'<= (cons character characters) #'char-upcase))
(defun char-not-lessp (character &rest characters)
  (%char-compare-all #'>= (cons character characters) #'char-upcase))

(defun standard-char-p (character)
  "Whether CHARACTER is one of the 96 standard characters (CLHS 2.1.3)."
  (unless (characterp character) (error 'type-error :datum character :expected-type 'character))
  (let ((code (char-code character)))
    (or (<= 32 code 126) (= code 10))))

(defun name-char (name)
  "The character named NAME, or NIL."
  (let ((name (string name)))
    (ignore-errors (read-from-string (concatenate 'string "#\\" name)))))
