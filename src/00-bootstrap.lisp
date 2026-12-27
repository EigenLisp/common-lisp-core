;;;; 00-bootstrap.lisp
;;;; The bootstrap layer of EigenLisp Core, in the language of the seed.
;;;;
;;;; Copyright (c) 2026 The EigenLisp Contributors. MIT License.
;;;;
;;;; The seed provides the special forms QUOTE, IF, PROGN, SETQ, LAMBDA and
;;;; FUNCTION, macros through %SET-MACRO, and primitives. This layer defines,
;;;; in that language, the functions and macros in which the compiler is
;;;; written. The compiler then compiles itself, and Core proper is compiled.
;;;; Lambda lists here have required parameters and &REST only.

;;; Functions are the contents of the function slots (slot 2) of symbols.
(%object-set 'fset 2 (lambda (name function) (%object-set name 2 function) name))

(fset 'list (lambda (&rest objects) objects))
(fset 'null (lambda (object) (eq object nil)))
(fset 'not (lambda (object) (eq object nil)))
(fset 'consp (lambda (object) (%fixnum-equal (%tag-of object) 3)))
(fset 'atom (lambda (object) (if (consp object) nil t)))
(fset 'listp (lambda (object) (if (consp object) t (null object))))
(fset 'symbolp (lambda (object) (%fixnum-equal (%widetag-of object) 15)))
(fset 'fixnump (lambda (object) (%fixnum-equal (%fixnum-logand (%tag-of object) 1) 0)))
(fset 'stringp (lambda (object) (%fixnum-equal (%widetag-of object) 47)))
;;; The only immediates that reach Lisp are characters and the unbound marker,
;;; which the seed returns at the end of input.
(fset (quote characterp) (lambda (object)
                           (if (%fixnum-equal (%tag-of object) 11)
                               (if (%end-of-input-p object) nil t)
                               nil)))
(fset 'functionp (lambda (object) (%fixnum-equal (%tag-of object) 5)))
(fset 'caar (lambda (x) (car (car x))))
(fset 'cadr (lambda (x) (car (cdr x))))
(fset 'cdar (lambda (x) (cdr (car x))))
(fset 'cddr (lambda (x) (cdr (cdr x))))
(fset 'caddr (lambda (x) (car (cdr (cdr x)))))
(fset 'cdddr (lambda (x) (cdr (cdr (cdr x)))))
(fset 'cadddr (lambda (x) (car (cdr (cdr (cdr x))))))
(fset 'first (lambda (x) (car x)))
(fset 'second (lambda (x) (car (cdr x))))
(fset 'third (lambda (x) (car (cdr (cdr x)))))
(fset 'fourth (lambda (x) (car (cdr (cdr (cdr x))))))
(fset 'rest (lambda (x) (cdr x)))

(fset '%append-two (lambda (a b) (if (null a) b (cons (car a) (%append-two (cdr a) b)))))
(fset '%append-lists (lambda (lists)
                       (if (null lists)
                           nil
                           (if (null (cdr lists))
                               (car lists)
                               (%append-two (car lists) (%append-lists (cdr lists)))))))
(fset 'append (lambda (&rest lists) (%append-lists lists)))

;;; Backquote, without nesting; 02-macros.lisp replaces it with the full form.
(fset '%quasiquote
      (lambda (x)
        (if (consp x)
            (if (eq (car x) 'unquote)
                (cadr x)
                (if (if (consp (car x)) (eq (car (car x)) 'unquote-splicing) nil)
                    (list 'append (cadr (car x)) (%quasiquote (cdr x)))
                    (list 'cons (%quasiquote (car x)) (%quasiquote (cdr x)))))
            (if (if (symbolp x) (if (eq x nil) nil (if (eq x t) nil t)) nil)
                (list 'quote x)
                x))))

;;; Property lists.
(fset '%plist-get (lambda (plist key)
                    (if (null plist)
                        nil
                        (if (eq (car plist) key) (cadr plist) (%plist-get (cddr plist) key)))))
(fset 'symbol-plist (lambda (symbol) (%object-ref symbol 3)))
(fset 'get (lambda (symbol key) (%plist-get (%object-ref symbol 3) key)))
(fset '%put (lambda (symbol key value)
              (%object-set symbol 3 (cons key (cons value (%object-ref symbol 3))))
              value))

;;; DEFMACRO: the expander applies a lambda of the macro's lambda list (with
;;; &BODY taken as &REST) to the arguments of the form.
(fset '%rest-lambda-list (lambda (list)
                           (if (null list)
                               nil
                               (if (eq (car list) '&body)
                                   (cons '&rest (cdr list))
                                   (cons (car list) (%rest-lambda-list (cdr list)))))))
(fset '%define-macro (lambda (name expander)
                       (%set-macro name expander)
                       (%put name '%macro-function expander)
                       name))
(%define-macro (quote quasiquote) (lambda (form environment) (%quasiquote (cadr form))))
(%define-macro (quote defmacro)
               (lambda (form environment)
                 `(progn (%define-macro ',(cadr form)
                                        (lambda (%form %environment)
                                          (apply (lambda ,(%rest-lambda-list (caddr form))
                                                   ,@(cdddr form))
                                                 (cdr %form))))
                         ',(cadr form))))

(defmacro defun (name parameters &body body)
  `(progn (fset ',name (lambda ,parameters ,@body)) ',name))

(fset 'mapcar (lambda (function list)
                (if (null list) nil (cons (funcall function (car list)) (mapcar function (cdr list))))))
(fset 'funcall (lambda (function &rest arguments) (apply function arguments)))
(fset 'mapc (lambda (function list)
              (if (null list) nil (progn (funcall function (car list)) (mapc function (cdr list))))))

(defmacro let (bindings &body body)
  `((lambda ,(mapcar (lambda (binding) (if (consp binding) (car binding) binding)) bindings)
      ,@body)
    ,@(mapcar (lambda (binding) (if (consp binding) (cadr binding) nil)) bindings)))

(defmacro let* (bindings &body body)
  (if (null bindings)
      `(progn ,@body)
      `(let (,(car bindings)) (let* ,(cdr bindings) ,@body))))

(defun %gensym-counter-next ()
  (setq *gensym-counter* (%fixnum-add *gensym-counter* 1)))
(setq *gensym-counter* 0)
;;; An uninterned symbol.
(defun gensym ()
  (let ((symbol (%allocate-object 15 5 5)))
    (%object-set symbol 0 "G")
    (%gensym-counter-next)
    symbol))

(defmacro cond (&rest clauses)
  (if (null clauses)
      nil
      (if (null (cdr (car clauses)))
          (let ((value (gensym)))
            `(let ((,value ,(car (car clauses))))
               (if ,value ,value (cond ,@(cdr clauses)))))
          `(if ,(car (car clauses))
               (progn ,@(cdr (car clauses)))
               (cond ,@(cdr clauses))))))

(defmacro and (&rest forms)
  (if (null forms)
      t
      (if (null (cdr forms))
          (car forms)
          `(if ,(car forms) (and ,@(cdr forms)) nil))))

(defmacro or (&rest forms)
  (if (null forms)
      nil
      (if (null (cdr forms))
          (car forms)
          (let ((value (gensym)))
            `(let ((,value ,(car forms)))
               (if ,value ,value (or ,@(cdr forms))))))))

(defmacro when (test &body body) `(if ,test (progn ,@body) nil))
(defmacro unless (test &body body) `(if ,test nil (progn ,@body)))

;;; (dolist (variable list) body...), without a result form or a block.
(defmacro dolist (specification &body body)
  `(mapc (lambda (,(car specification)) ,@body) ,(cadr specification)))

(defmacro push (object variable) `(setq ,variable (cons ,object ,variable)))

;;; (case key (keys body...)...): keys compared with EQL; T or OTHERWISE last.
(defmacro case (key &rest clauses)
  (let ((value (gensym)))
    `(let ((,value ,key))
       (cond ,@(mapcar (lambda (clause)
                         ;; A clause without forms gives NIL.
                         (if (if (eq (car clause) t) t (eq (car clause) 'otherwise))
                             `(t nil ,@(cdr clause))
                             `((%member-eql ,value ',(if (listp (car clause))
                                                          (car clause)
                                                          (list (car clause))))
                               nil ,@(cdr clause))))
                       clauses)))))

;;; Equality and lists.

(defun eql (a b)
  (if (eq a b)
      t
      (if (if (%fixnum-equal (%widetag-of a) 111) (%fixnum-equal (%widetag-of b) 111) nil)
          (if (%fixnum-equal (%double-high-bits a) (%double-high-bits b))
              (%fixnum-equal (%double-low-bits a) (%double-low-bits b))
              nil)
          nil)))
(defun %member-eql (item list)
  (cond ((null list) nil) ((eql item (car list)) list) (t (%member-eql item (cdr list)))))
(defun member (item list) (%member-eql item list))
(defun memq (item list) (cond ((null list) nil) ((eq item (car list)) list) (t (memq item (cdr list)))))
(defun assoc (key alist)
  (cond ((null alist) nil)
        ((and (car alist) (eql key (car (car alist)))) (car alist))
        (t (assoc key (cdr alist)))))
(defun assq (key alist)
  (cond ((null alist) nil)
        ((and (car alist) (eq key (car (car alist)))) (car alist))
        (t (assq key (cdr alist)))))
(defun string= (a b)
  (and (stringp a) (stringp b) (%string-equal a b 0 (%object-ref a 0))))
(defun %string-equal (a b index length)
  (cond ((not (%fixnum-equal (%object-ref b 0) length)) nil)
        ((%fixnum-equal index length) t)
        ((%fixnum-equal (%raw-ref32 a index) (%raw-ref32 b index))
         (%string-equal a b (%fixnum-add index 1) length))
        (t nil)))
(defun equal (a b)
  (cond ((eql a b) t)
        ((and (consp a) (consp b)) (and (equal (car a) (car b)) (equal (cdr a) (cdr b))))
        ((and (stringp a) (stringp b)) (string= a b))
        (t nil)))
(defun length (list) (%length list 0))
(defun %length (list count) (if (null list) count (%length (cdr list) (%fixnum-add count 1))))
(defun reverse (list) (%reverse list nil))
(defun %reverse (list result) (if (null list) result (%reverse (cdr list) (cons (car list) result))))
(defun nreverse (list) (%reverse list nil))
(defun nthcdr (n list) (if (%fixnum-equal n 0) list (nthcdr (%fixnum-sub n 1) (cdr list))))
(defun nth (n list) (car (nthcdr n list)))
(defun last (list) (if (consp (cdr list)) (last (cdr list)) list))
(defun position (item list) (%position item list 0))
(defun %position (item list index)
  (cond ((null list) nil)
        ((eql item (car list)) index)
        (t (%position item (cdr list) (%fixnum-add index 1)))))
(defun list* (&rest objects)
  (if (null (cdr objects)) (car objects) (cons (car objects) (apply #'list* (cdr objects)))))
(defun remove-if-not (predicate list)
  (cond ((null list) nil)
        ((funcall predicate (car list)) (cons (car list) (remove-if-not predicate (cdr list))))
        (t (remove-if-not predicate (cdr list)))))
(defun some (predicate list)
  (cond ((null list) nil) ((funcall predicate (car list))) (t (some predicate (cdr list)))))
(defun every (predicate list)
  (cond ((null list) t) ((funcall predicate (car list)) (every predicate (cdr list))) (t nil)))

;;; Fixnum arithmetic, with two arguments.
(defun + (a b) (%fixnum-add a b))
(defun - (a b) (%fixnum-sub a b))
(defun * (a b) (%fixnum-mul a b))
(defun < (a b) (%fixnum-less a b))
(defun <= (a b) (%fixnum-less-equal a b))
(defun > (a b) (%fixnum-less b a))
(defun >= (a b) (%fixnum-less-equal b a))
(defun = (a b) (%fixnum-equal a b))
(defun 1+ (n) (%fixnum-add n 1))
(defun 1- (n) (%fixnum-sub n 1))
(defun zerop (n) (%fixnum-equal n 0))
(defun ash (n count) (%fixnum-shift n count))
(defun logand (a b) (%fixnum-logand a b))
(defun logior (a b) (%fixnum-logior a b))

;;; Vectors and octet vectors, made from lists.
(defun %make-simple-vector (length)
  (let ((vector (%allocate-object 31 (+ length 1) (+ length 1))))
    (%object-set vector 0 length)
    vector))
(defun %list-to-vector (list)
  (let ((vector (%make-simple-vector (length list))))
    (%fill-vector vector list 1)
    vector))
(defun %fill-vector (vector list index)
  (when list
    (%object-set vector index (car list))
    (%fill-vector vector (cdr list) (+ index 1))))
(defun %list-to-octets (list)
  (let* ((length (length list))
         (octets (%allocate-object 63 1 (+ 1 (ash (+ length 7) -3)))))
    (%object-set octets 0 length)
    (%fill-octets octets list 0)
    octets))
(defun %fill-octets (octets list index)
  (when list
    (%raw-set8 octets index (car list))
    (%fill-octets octets (cdr list) (+ index 1))))

;;; Minimal output, for errors during the bootstrap: strings, symbols, fixnums
;;; and lists, on the file descriptor DESCRIPTOR.
(defun %write-string (descriptor string)
  (let ((octets (%list-to-octets (%string-codes string 0))))
    (%write-octets descriptor octets 0 (%object-ref octets 0))))
(defun %string-codes (string index)
  (if (= index (%object-ref string 0))
      nil
      (cons (%raw-ref32 string index) (%string-codes string (+ index 1)))))
(defun %write-fixnum (descriptor n)
  (if (< n 0)
      (progn (%write-string descriptor "-") (%write-fixnum descriptor (- 0 n)))
      (progn (when (>= n 10) (%write-fixnum descriptor (%fixnum-quotient n 10)))
             (%write-octets descriptor (%list-to-octets (list (+ 48 (%fixnum-remainder n 10)))) 0 1))))
(defun %write-object (descriptor object)
  (cond ((null object) (%write-string descriptor "NIL"))
        ((symbolp object) (%write-string descriptor (%object-ref object 0)))
        ((fixnump object) (%write-fixnum descriptor object))
        ((stringp object) (%write-string descriptor "\"") (%write-string descriptor object)
                          (%write-string descriptor "\""))
        ((consp object) (%write-string descriptor "(") (%write-list descriptor object)
                        (%write-string descriptor ")"))
        (t (%write-string descriptor "#<object>"))))
(defun %write-list (descriptor list)
  (%write-object descriptor (car list))
  (cond ((null (cdr list)) nil)
        ((consp (cdr list)) (%write-string descriptor " ") (%write-list descriptor (cdr list)))
        (t (%write-string descriptor " . ") (%write-object descriptor (cdr list)))))
(defun %newline (descriptor) (%write-octets descriptor (%list-to-octets (list 10)) 0 1))

;;; ERROR during the bootstrap: writes the message and its arguments on
;;; standard error, and exits with status 1. Core replaces it with the
;;; condition system.
(defun error (message &rest arguments)
  (%write-string 2 "Error: ")
  (%write-object 2 message)
  (dolist (argument arguments) (%write-string 2 " ") (%write-object 2 argument))
  (%newline 2)
  (%halt 1))
