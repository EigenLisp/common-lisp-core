;;;; 27-restarts.lisp
;;;; Restarts as the standard defines them (CLHS 9.1.4.2): the class RESTART,
;;;; interactive functions, restarts associated with conditions, and the
;;;; operators that use them; CCASE and CTYPECASE.
;;;;
;;;; Copyright (c) 2026 The EigenLisp Contributors. MIT License.
;;;;
;;;; 09-conditions.lisp defines restarts of four slots for the boot. A restart
;;;; here is a structure of type RESTART of six: its name, its function, its
;;;; report, its test, its interactive function, and the conditions it is
;;;; associated with. The functions of 09-conditions.lisp that make and read
;;;; restarts are redefined here, so that the restarts that compiled code of
;;;; the earlier files establishes have the same form.

(defun %make-restart (name function report test &optional interactive)
  "A restart of NAME that calls FUNCTION; REPORT is a string or a function of
a stream, TEST a function of a condition, and INTERACTIVE a function of no
arguments that returns the list of its arguments."
  (let ((restart (%make-structure 'restart 6)))
    (%structure-set restart 0 name)
    (%structure-set restart 1 function)
    (%structure-set restart 2 report)
    (%structure-set restart 3 test)
    (%structure-set restart 4 interactive)
    (%structure-set restart 5 nil)
    restart))

(defun %restart-conditions (restart) (%structure-ref restart 5))
(defun %restart-interactive (restart) (%structure-ref restart 4))

(define-condition %simple-control-error (simple-condition control-error) ())

(defun %restart-visible-p (restart condition)
  "Whether RESTART is visible for CONDITION: its test allows it, and it is
associated with CONDITION or with no condition (CLHS 9.1.4.2.2)."
  (let ((test (%structure-ref restart 3))
        (conditions (%restart-conditions restart)))
    (and (or (null test) (funcall test condition))
         (or (null condition) (null conditions) (member condition conditions)))))

(defun compute-restarts (&optional condition)
  "The restarts that are active and visible for CONDITION, the most recently
established first."
  (remove-if-not (lambda (restart) (%restart-visible-p restart condition))
                 (apply #'append *restart-clusters*)))

(defun find-restart (identifier &optional condition)
  "The most recently established active restart named IDENTIFIER that is
visible for CONDITION; or IDENTIFIER itself, a restart that is active."
  (if (%restart-p identifier)
      (and (find identifier (apply #'append *restart-clusters*)) identifier)
      (find identifier (compute-restarts condition) :key #'restart-name)))

(defun invoke-restart (restart &rest arguments)
  "Calls the function of RESTART, an active restart or the name of one, with
ARGUMENTS."
  (let ((found (find-restart restart)))
    (unless found
      (error '%simple-control-error :format-control "The restart ~S is not active."
                                   :format-arguments (list restart)))
    (apply (%restart-function found) arguments)))

(defun invoke-restart-interactively (restart)
  "Calls the function of RESTART with the arguments that its interactive
function returns, or with none."
  (let ((found (find-restart restart)))
    (unless found
      (error '%simple-control-error :format-control "The restart ~S is not active."
                                   :format-arguments (list restart)))
    (let ((interactive (%restart-interactive found)))
      (apply (%restart-function found) (if interactive (funcall interactive) nil)))))

(defmacro restart-bind (bindings &body body)
  "Evaluates BODY with the restarts of BINDINGS active: each a name, a
function, and the options :REPORT-FUNCTION, :TEST-FUNCTION and
:INTERACTIVE-FUNCTION."
  `(let ((*restart-clusters*
           (cons (list ,@(mapcar (lambda (binding)
                                   (destructuring-bind (name function &key report-function test-function
                                                             interactive-function)
                                       binding
                                     `(%make-restart ',name ,function ,report-function ,test-function
                                                     ,interactive-function)))
                                 bindings))
                 *restart-clusters*)))
     ,@body))

(defmacro with-condition-restarts (condition-form restarts-form &body body)
  "Evaluates BODY with the restarts of RESTARTS-FORM associated with the
condition of CONDITION-FORM."
  (let ((condition (gensym "CONDITION")) (restarts (gensym "RESTARTS")))
    `(let ((,condition ,condition-form) (,restarts ,restarts-form))
       (unwind-protect
            (progn (dolist (restart ,restarts)
                     (%structure-set restart 5 (cons ,condition (%restart-conditions restart))))
                   ,@body)
         (dolist (restart ,restarts)
           (%structure-set restart 5 (remove ,condition (%restart-conditions restart) :count 1)))))))

(defun %restart-clause-options (clause)
  "The options :REPORT, :TEST and :INTERACTIVE at the head of the body of the
restart-case CLAUSE, as a property list."
  (let ((options nil) (body (cddr clause)))
    (loop (if (and (member (car body) '(:report :test :interactive)) (cdr body))
              (progn (push (car body) options) (push (cadr body) options) (setq body (cddr body)))
              (return (nreverse options))))))

(defun %restart-clause-body (clause)
  (let ((body (cddr clause)))
    (loop (if (and (member (car body) '(:report :test :interactive)) (cdr body))
              (setq body (cddr body))
              (return body)))))

(defun %signaling-form (form environment)
  "FORM, macroexpanded, when it is a call of SIGNAL, ERROR, CERROR or WARN, whose
condition restart-case associates with its restarts (CLHS RESTART-CASE)."
  (let ((expansion (macroexpand form environment)))
    (and (consp expansion) (member (car expansion) '(signal error cerror warn)) expansion)))

(defmacro restart-case (form &rest clauses &environment environment)
  "Evaluates FORM with the restarts of CLAUSES; invoking one exits to its
clause with its arguments."
  (let* ((block (gensym "RESTART-CASE"))
         (arguments (gensym "ARGUMENTS"))
         (tags (mapcar (lambda (clause) (declare (ignore clause)) (gensym "RESTART")) clauses))
         (signaling (%signaling-form form environment))
         (bindings (mapcar (lambda (clause tag)
                             (let* ((options (%restart-clause-options clause))
                                    (report (getf options :report))
                                    (test (getf options :test))
                                    (interactive (getf options :interactive)))
                               `(,(car clause)
                                 (lambda (&rest rest) (setq ,arguments rest) (go ,tag))
                                 :report-function ,(cond ((stringp report) report)
                                                         (report `(function ,report))
                                                         (t nil))
                                 :test-function ,(if test `(function ,test) nil)
                                 :interactive-function ,(if interactive `(function ,interactive) nil))))
                           clauses tags))
         (body (if signaling
                   (let ((condition (gensym "CONDITION")))
                     (if (eq (car signaling) 'cerror)
                         (let ((arguments (gensym "ARGUMENTS")))
                           `(let* ((,arguments (list ,@(cdddr signaling)))
                                   (,condition (%coerce-to-condition ,(third signaling) ,arguments 'simple-error)))
                              (with-condition-restarts ,condition (car *restart-clusters*)
                                (%cerror ,(second signaling) ,condition ,arguments))))
                         `(let ((,condition (%coerce-to-condition ,(second signaling) (list ,@(cddr signaling))
                                                                  ',(case (car signaling)
                                                                      ((signal) 'simple-condition)
                                                                      ((warn) 'simple-warning)
                                                                      (t 'simple-error)))))
                            (with-condition-restarts ,condition (car *restart-clusters*)
                              (,(car signaling) ,condition)))))
                   form)))
    `(block ,block
       (let ((,arguments nil))
         (tagbody
            (return-from ,block (restart-bind ,bindings ,body))
            ,@(mapcan (lambda (clause tag)
                        (list tag
                              `(return-from ,block
                                 (apply (lambda ,(cadr clause) ,@(%restart-clause-body clause))
                                        ,arguments))))
                      clauses tags))))))

(defmacro with-simple-restart ((name control &rest arguments) &body body)
  "Evaluates BODY with a restart NAME, reported by CONTROL and ARGUMENTS, that
returns NIL and T."
  `(restart-case (progn ,@body)
     (,name () :report (lambda (stream) (format stream ,control ,@arguments)) (values nil t))))

;;; The restart functions (CLHS 9.2): those of ABORT and MUFFLE-WARNING
;;; signal a control error when there is no restart of their name.

(defun abort (&optional condition)
  "Invokes the restart ABORT visible for CONDITION."
  (let ((restart (find-restart 'abort condition)))
    (if restart
        (invoke-restart restart)
        (error '%simple-control-error :format-control "There is no restart ABORT."))))

(defun continue (&optional condition)
  "Invokes the restart CONTINUE visible for CONDITION, if there is one."
  (let ((restart (find-restart 'continue condition))) (when restart (invoke-restart restart))))

(defun muffle-warning (&optional condition)
  "Invokes the restart MUFFLE-WARNING visible for CONDITION."
  (let ((restart (find-restart 'muffle-warning condition)))
    (if restart
        (invoke-restart restart)
        (error '%simple-control-error :format-control "There is no restart MUFFLE-WARNING."))))

(defun use-value (value &optional condition)
  "Invokes the restart USE-VALUE visible for CONDITION with VALUE, if there is one."
  (let ((restart (find-restart 'use-value condition))) (when restart (invoke-restart restart value))))

(defun store-value (value &optional condition)
  "Invokes the restart STORE-VALUE visible for CONDITION with VALUE, if there is one."
  (let ((restart (find-restart 'store-value condition))) (when restart (invoke-restart restart value))))

(defun cerror (continue-control datum &rest arguments)
  "Signals the error of DATUM and ARGUMENTS with a restart CONTINUE, reported
by CONTINUE-CONTROL and ARGUMENTS, associated with it; returns NIL when it is
continued."
  (%cerror continue-control (%coerce-to-condition datum arguments 'simple-error) arguments))

(defun %cerror (continue-control condition arguments)
  "CERROR of CONDITION, with ARGUMENTS for CONTINUE-CONTROL."
  (with-simple-restart (continue "~?" continue-control arguments)
    (with-condition-restarts condition (car *restart-clusters*)
      (error condition)))
  nil)

(defun warn (datum &rest arguments)
  "Signals the warning of DATUM and ARGUMENTS with a restart MUFFLE-WARNING;
unless it is muffled, reports it on *ERROR-OUTPUT*."
  (let ((condition (%coerce-to-condition datum arguments 'simple-warning)))
    (unless (typep condition 'warning)
      (error 'simple-type-error :datum condition :expected-type 'warning
                                :format-control "~S is not a warning." :format-arguments (list condition)))
    (restart-case (with-condition-restarts condition (car *restart-clusters*)
                    (%signal condition)
                    (let ((*print-escape* nil))
                      (format *error-output* "~&Warning: ~A~%" condition)))
      (muffle-warning () nil))
    nil))

;;; Restarts are printed by their reports when *PRINT-ESCAPE* is false.
(let ((previous *print-object-hook*))
  (setq *print-object-hook*
        (lambda (object stream)
          (cond ((and (%structure-p object) (%restart-p object))
                 (if (or *print-escape* *print-readably*)
                     (progn (write-string "#<RESTART " stream)
                            (prin1 (restart-name object) stream)
                            (write-string ">" stream))
                     (%report-restart object stream))
                 t)
                (previous (funcall previous object stream))
                (t nil)))))

;;; CCASE and CTYPECASE: a type error with a restart STORE-VALUE that stores
;;; a new value in the place and tries again (CLHS 5.3).

(defun %ccase-expansion (keyplace clauses expected-type typecase)
  (let ((value (gensym "KEY")) (block (gensym "CCASE")))
    `(block ,block
       (loop (let ((,value ,keyplace))
               (,(if typecase 'typecase 'case) ,value
                ,@(mapcar (lambda (clause)
                            ;; In CCASE, T and OTHERWISE are keys like the others.
                            (list (if (and (not typecase) (car clause) (atom (car clause)))
                                      (list (car clause))
                                      (car clause))
                                  (list 'return-from block (cons 'progn (cdr clause)))))
                          clauses)
                (t (restart-case (error 'simple-type-error :datum ,value :expected-type ',expected-type
                                                          :format-control "The value ~S of ~S is not of type ~S."
                                                          :format-arguments (list ,value ',keyplace ',expected-type))
                     (store-value (new)
                       :report (lambda (stream) (format stream "Store a new value in ~S." ',keyplace))
                       :interactive (lambda () (list (eval (read *query-io*))))
                       (setf ,keyplace new))))))))))

(defmacro ccase (keyplace &rest clauses)
  "As CASE, but when no clause matches, signals a type error that can be
continued by storing a new value in KEYPLACE."
  (%ccase-expansion keyplace clauses
                    (cons 'member (mapcan (lambda (clause)
                                            (if (listp (car clause)) (copy-list (car clause)) (list (car clause))))
                                          clauses))
                    nil))

(defmacro ctypecase (keyplace &rest clauses)
  "As TYPECASE, but when no clause matches, signals a type error that can be
continued by storing a new value in KEYPLACE."
  (%ccase-expansion keyplace clauses (cons 'or (mapcar #'car clauses)) t))

;;; Correctable package errors (CLHS 11.1.1.2.5). MAKE-PACKAGE of a name in use,
;;; EXPORT of a symbol that is not accessible, and IMPORT of a symbol whose name
;;; is that of another accessible symbol signal a PACKAGE-ERROR with a
;;; CONTINUE restart.

(define-condition %simple-package-error (simple-condition package-error) ())

(defun %package-error (package control &rest arguments)
  "Signals a correctable PACKAGE-ERROR about PACKAGE; returns when continued."
  (restart-case (error '%simple-package-error :package package :format-control control
                                              :format-arguments arguments)
    (continue () :report "Continue, as described in the report." nil)))

(let ((make-package (symbol-function 'make-package))
      (export (symbol-function 'export))
      (import (symbol-function 'import)))
  (fset 'make-package
        (lambda (name &rest options)
          (let ((existing (find-if #'find-package (cons name (getf options :nicknames)))))
            (if existing
                (progn (%package-error (string existing) "A package named ~A exists; continuing returns it."
                                       (string existing))
                       (find-package existing))
                (apply make-package name options)))))
  (fset 'export
        (lambda (symbols &optional (package *package*))
          (let ((package (%package package)))
            (dolist (symbol (%symbols symbols))
              (unless (multiple-value-bind (found status) (find-symbol (symbol-name symbol) package)
                        (and status (eq found symbol)))
                (%package-error package "~S is not accessible in ~A; continuing imports it."
                                symbol (package-name package))
                (funcall import symbol package)))
            ;; Exporting a symbol must not conflict with a symbol of the same
            ;; name that is present in a package that uses PACKAGE and does not
            ;; shadow it (CLHS 11.1.1.2.5).
            (dolist (symbol (%symbols symbols))
              (dolist (user (package-used-by-list package))
                (multiple-value-bind (found status) (find-symbol (symbol-name symbol) user)
                  (when (and status (not (eq found symbol)) (not (eq status :inherited))
                             (not (member found (package-shadowing-symbols user))))
                    (%package-error user "Exporting ~S from ~A conflicts with ~S in ~A; continuing exports it."
                                    symbol (package-name package) found (package-name user))))))
            (funcall export symbols package))))
  (fset 'import
        (lambda (symbols &optional (package *package*))
          (let ((package (%package package)))
            (dolist (symbol (%symbols symbols))
              (multiple-value-bind (found status) (find-symbol (symbol-name symbol) package)
                (when (and status (not (eq found symbol)))
                  (%package-error package "Importing ~S conflicts with ~S in ~A; continuing does not import it."
                                  symbol found (package-name package))
                  (setq symbols (remove symbol (%symbols symbols))))))
            (funcall import symbols package)))))

;;; UNINTERN of a shadowing symbol must not leave a conflict between symbols of
;;; the same name inherited from different packages (CLHS 11.1.1.2.5).
(let ((unintern (symbol-function 'unintern)))
  (fset 'unintern
        (lambda (symbol &optional (package *package*))
          (let ((package (%package package)))
            (when (member symbol (package-shadowing-symbols package))
              (let ((inherited nil))
                (dolist (used (package-use-list package))
                  (multiple-value-bind (found status) (find-symbol (symbol-name symbol) used)
                    (when (eq status :external) (pushnew found inherited))))
                (when (cdr inherited)
                  (%package-error package "Uninterning ~S from ~A leaves ~S in conflict; continuing uninterns it."
                                  symbol (package-name package) inherited))))
            (funcall unintern symbol package)))))
