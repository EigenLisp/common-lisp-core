;;;; 09-conditions.lisp
;;;; The condition system: conditions, handlers and restarts.
;;;;
;;;; Copyright (c) 2026 The EigenLisp Contributors. MIT License.
;;;;
;;;; Conditions are instances of classes defined by DEFINE-CONDITION. Handlers
;;;; and restarts are kept in clusters bound dynamically. The traps of the VLM
;;;; are signaled as conditions through the trap handler, global 0 of the VLM.
;;;;
;;;; Before this file, errors were signaled with a message and objects, not a
;;;; format control: a simple error whose control string has no directive is
;;;; reported with its arguments after it.

;;; Conditions

(defclass condition () ())

(defmacro define-condition (name parents slots &rest options)
  "Defines the condition type NAME."
  (let ((report (cadr (assoc :report options))))
    `(progn
       (defclass ,name ,(or parents '(condition)) ,slots
         ,@(remove-if (lambda (option) (member (car option) '(:report :documentation))) options))
       ,@(when report
           `((setf (get ',name '%report)
                   ,(if (stringp report)
                        `(lambda (condition stream) (write-string ,report stream))
                        `(function ,report)))))
       ',name)))
(%wrap-definer 'define-condition
               (lambda (form) (%record-form (second form) 'type (%option-documentation (cdr (cdddr form))))))

(defmethod print-object ((condition condition) stream)
  (if *print-escape*
      (print-unreadable-object (condition stream :type t))
      (let ((class (find-if (lambda (c) (get (%class-name c) '%report))
                            (class-precedence-list (class-of condition)))))
        (if class
            (funcall (get (%class-name class) '%report) condition stream)
            (print-unreadable-object (condition stream :type t))))))

(define-condition warning (condition) ())
(define-condition style-warning (warning) ())
(define-condition serious-condition (condition) ())
(define-condition error (serious-condition) ())

(defun %report-simple-condition (condition stream)
  (let ((control (simple-condition-format-control condition))
        (arguments (simple-condition-format-arguments condition)))
    (if (and (stringp control) (not (find #\~ control)) arguments)
        (progn (write-string control stream)
               (dolist (argument arguments) (write-char #\Space stream) (prin1 argument stream)))
        (apply #'format stream control arguments))))

(define-condition simple-condition (condition)
  ((format-control :initarg :format-control :initform "" :reader simple-condition-format-control)
   (format-arguments :initarg :format-arguments :initform nil :reader simple-condition-format-arguments))
  (:report %report-simple-condition))


(define-condition simple-error (simple-condition error) ())
(define-condition simple-warning (simple-condition warning) ())

(define-condition type-error (error)
  ((datum :initarg :datum :reader type-error-datum)
   (expected-type :initarg :expected-type :reader type-error-expected-type))
  (:report (lambda (condition stream)
             (format stream "The value ~S is not of type ~S."
                     (type-error-datum condition) (type-error-expected-type condition)))))
(define-condition simple-type-error (simple-condition type-error) ())

(define-condition program-error (error) ())
(define-condition simple-program-error (simple-condition program-error) ())
(defun %program-error (message &rest objects)
  (error 'simple-program-error :format-control "~A~{ ~S~}" :format-arguments (list message objects)))
(define-condition control-error (error) ())
(define-condition parse-error (error) ())
(define-condition %simple-parse-error (simple-condition parse-error) ())
(define-condition storage-condition (serious-condition) ())

(define-condition cell-error (error) ((name :initarg :name :reader cell-error-name)))
(define-condition unbound-variable (cell-error) ()
  (:report (lambda (condition stream)
             (format stream "The variable ~S is unbound." (cell-error-name condition)))))
(define-condition undefined-function (cell-error) ()
  (:report (lambda (condition stream)
             (format stream "The function ~S is undefined." (cell-error-name condition)))))
(define-condition unbound-slot (cell-error) ((instance :initarg :instance :reader unbound-slot-instance))
  (:report (lambda (condition stream)
             (format stream "The slot ~S is unbound." (cell-error-name condition)))))

(define-condition arithmetic-error (error)
  ((operation :initarg :operation :initform nil :reader arithmetic-error-operation)
   (operands :initarg :operands :initform nil :reader arithmetic-error-operands)))
(define-condition division-by-zero (arithmetic-error) ()
  (:report "Division by zero."))
(define-condition floating-point-overflow (arithmetic-error) ())
(define-condition floating-point-underflow (arithmetic-error) ())
(define-condition floating-point-inexact (arithmetic-error) ())
(define-condition floating-point-invalid-operation (arithmetic-error) ())

(define-condition package-error (error) ((package :initarg :package :reader package-error-package)))
(define-condition stream-error (error) ((stream :initarg :stream :reader stream-error-stream)))
(define-condition end-of-file (stream-error) ())
(define-condition reader-error (parse-error stream-error) ())
(define-condition file-error (error) ((pathname :initarg :pathname :reader file-error-pathname)))

(defun make-condition (type &rest initargs)
  "A condition of TYPE, a condition type: for a compound type specifier, a
condition of the first condition class named in it."
  (apply #'%make-instance
         (if (consp type)
             (or (find-if (lambda (part) (and (symbolp part) (find-class part nil))) (cdr type))
                 (error 'type-error :datum type :expected-type 'symbol))
             type)
         initargs))

;;; The condition designated by DATUM and ARGUMENTS, with DEFAULT-TYPE for a
;;; format control.
(defun %coerce-to-condition (datum arguments default-type)
  (cond ((typep datum 'condition)
         ;; A condition takes no further arguments (CLHS 9.1.2.1).
         (when arguments
           (error 'type-error :datum arguments :expected-type 'null))
         datum)
        ((symbolp datum) (apply #'make-condition datum arguments))
        (t (make-condition default-type :format-control datum :format-arguments arguments))))

;;; Handlers

;;; A list of clusters, innermost first; each cluster a list of (TYPE .
;;; FUNCTION).
(defvar *handler-clusters* nil)

(defun signal (datum &rest arguments)
  "Signals the condition designated by DATUM and ARGUMENTS; returns NIL when
no handler takes a non-local exit."
  (let ((condition (%coerce-to-condition datum arguments 'simple-condition)))
    (%signal condition)))

(defun %signal (condition)
  (let ((clusters *handler-clusters*))
    (loop (when (null clusters) (return nil))
          (let ((cluster (pop clusters)))
            ;; A handler runs with the handlers outside its own cluster.
            (let ((*handler-clusters* clusters))
              (dolist (binding cluster)
                (when (typep condition (car binding)) (funcall (cdr binding) condition))))))))

(defmacro handler-bind (bindings &body body)
  `(let ((*handler-clusters*
           (cons (list ,@(mapcar (lambda (binding) `(cons ',(car binding) ,(cadr binding))) bindings))
                 *handler-clusters*)))
     ,@body))

(defmacro handler-case (form &rest clauses)
  "Evaluates FORM; a condition of the type of a clause exits to that clause."
  (let ((block (gensym "HANDLER-CASE"))
        (condition (gensym "CONDITION"))
        (no-error (assoc :no-error clauses))
        (clauses (remove :no-error clauses :key #'car)))
    (let ((tags (mapcar (lambda (clause) (gensym "CLAUSE")) clauses)))
      `(block ,block
         (let ((,condition nil))
           (tagbody
              ,(if no-error
                   `(return-from ,block
                      (multiple-value-call (lambda ,(cadr no-error) ,@(cddr no-error))
                        (handler-bind ,(mapcar (lambda (clause tag)
                                                 `(,(car clause) (lambda (c) (setq ,condition c) (go ,tag))))
                                               clauses tags)
                          ,form)))
                   `(return-from ,block
                      (handler-bind ,(mapcar (lambda (clause tag)
                                               `(,(car clause) (lambda (c) (setq ,condition c) (go ,tag))))
                                             clauses tags)
                        ,form)))
              ,@(mapcan (lambda (clause tag)
                          (list tag
                                `(return-from ,block
                                   ,(if (cadr clause)
                                        `(let ((,(car (cadr clause)) ,condition)) ,@(cddr clause))
                                        `(locally ,@(cddr clause))))))
                        clauses tags)))))))

(defmacro ignore-errors (&body body)
  `(handler-case (progn ,@body) (error (condition) (values nil condition))))

;;; Restarts

(defvar *restart-clusters* nil)

;;; A restart: a structure of type RESTART holding its name, its function,
;;; its report and its test.
(defun %make-restart (name function report test)
  (let ((restart (%make-structure 'restart 4)))
    (%structure-set restart 0 name)
    (%structure-set restart 1 function)
    (%structure-set restart 2 report)
    (%structure-set restart 3 test)
    restart))
(defun restart-name (restart) (%structure-ref restart 0))
(defun %restart-function (restart) (%structure-ref restart 1))
(defun %restart-p (object) (eq (%structure-type object) 'restart))

(defun %report-restart (restart stream)
  (let ((report (%structure-ref restart 2)))
    (cond ((stringp report) (write-string report stream))
          (report (funcall report stream))
          (t (prin1 (restart-name restart) stream)))))

(defun compute-restarts (&optional condition)
  (remove-if-not (lambda (restart)
                   (let ((test (%structure-ref restart 3))) (or (null test) (funcall test condition))))
                 (apply #'append *restart-clusters*)))

(defun find-restart (identifier &optional condition)
  (if (%restart-p identifier)
      identifier
      (find identifier (compute-restarts condition) :key #'restart-name)))

(defun invoke-restart (restart &rest arguments)
  (let ((found (find-restart restart)))
    (unless found (error 'control-error))
    (apply (%restart-function found) arguments)))

(defun invoke-restart-interactively (restart) (invoke-restart restart))

(defmacro restart-bind (bindings &body body)
  `(let ((*restart-clusters*
           (cons (list ,@(mapcar (lambda (binding)
                                   (destructuring-bind (name function &key report-function test-function
                                                             interactive-function)
                                       binding
                                     `(%make-restart ',name ,function ,report-function ,test-function)))
                                 bindings))
                 *restart-clusters*)))
     ,@body))

(defmacro restart-case (form &rest clauses)
  "Evaluates FORM with the restarts of CLAUSES; invoking one exits to its
clause with its arguments."
  (let ((block (gensym "RESTART-CASE"))
        (arguments (gensym "ARGUMENTS"))
        (tags (mapcar (lambda (clause) (gensym "RESTART")) clauses)))
    `(block ,block
       (let ((,arguments nil))
         (tagbody
            (return-from ,block
              (restart-bind
                  ,(mapcar (lambda (clause tag)
                             (let ((report (getf (%restart-clause-options clause) :report))
                                   (test (getf (%restart-clause-options clause) :test)))
                               `(,(car clause)
                                 (lambda (&rest rest) (setq ,arguments rest) (go ,tag))
                                 :report-function
                                 ,(cond ((stringp report) report)
                                        (report `(function ,report))
                                        (t nil))
                                 :test-function ,(if test `(function ,test) nil))))
                           clauses tags)
                ,form))
            ,@(mapcan (lambda (clause tag)
                        (list tag
                              `(return-from ,block
                                 (apply (lambda ,(cadr clause) ,@(%restart-clause-body clause))
                                        ,arguments))))
                      clauses tags))))))

(defun %restart-clause-options (clause)
  (let ((options nil) (body (cddr clause)))
    (loop (if (and (keywordp (car body)) (cdr body))
              (progn (push (car body) options) (push (cadr body) options) (setq body (cddr body)))
              (return (nreverse options))))))
(defun %restart-clause-body (clause)
  (let ((body (cddr clause)))
    (loop (if (and (keywordp (car body)) (cdr body)) (setq body (cddr body)) (return body)))))

(defmacro with-simple-restart ((name control &rest arguments) &body body)
  `(restart-case (progn ,@body)
     (,name () :report (lambda (stream) (format stream ,control ,@arguments)) (values nil t))))

(defun abort (&optional condition) (invoke-restart 'abort))
(defun continue (&optional condition)
  (let ((restart (find-restart 'continue condition))) (when restart (invoke-restart restart))))
(defun muffle-warning (&optional condition) (invoke-restart 'muffle-warning))
(defun use-value (value &optional condition)
  (let ((restart (find-restart 'use-value condition))) (when restart (invoke-restart restart value))))
(defun store-value (value &optional condition)
  (let ((restart (find-restart 'store-value condition))) (when restart (invoke-restart restart value))))

;;; Signaling errors and warnings

(defvar *debugger-hook* nil)
(defvar *break-on-signals* nil)

(defun %condition-report (condition)
  "The report of CONDITION as a string; when printing the report signals an
error, as printing a string of element type NIL does (plan decision 2.13), a
description of CONDITION that names its type."
  (handler-case (let ((*print-escape* nil)) (princ-to-string condition))
    (error () (format nil "#<~S, whose report cannot be printed>" (type-of condition)))))

(defun invoke-debugger (condition)
  "Reports CONDITION and the restarts, then invokes the restart ABORT, or
exits with status 1 when there is none."
  (when *debugger-hook*
    (let ((hook *debugger-hook*) (*debugger-hook* nil)) (funcall hook condition hook)))
  (format *error-output* "~&Error: ~A~%" (%condition-report condition))
  (let ((restarts (compute-restarts condition)))
    (when restarts
      (format *error-output* "Restarts:~%")
      (let ((i 0))
        (dolist (restart restarts)
          (format *error-output* "  ~D: [~A] " i (restart-name restart))
          (%report-restart restart *error-output*)
          (terpri *error-output*)
          (setq i (+ i 1))))))
  (if (find-restart 'abort condition)
      (invoke-restart 'abort)
      (%halt 1)))

(defun error (datum &rest arguments)
  "Signals the error designated by DATUM and ARGUMENTS; when no handler exits,
invokes the debugger."
  (let ((condition (%coerce-to-condition datum arguments 'simple-error)))
    (%signal condition)
    (invoke-debugger condition)))

(defun cerror (continue-control datum &rest arguments)
  (with-simple-restart (continue "~A" (apply #'format nil continue-control arguments))
    (apply #'error datum arguments))
  nil)

(defun warn (datum &rest arguments)
  (let ((condition (%coerce-to-condition datum arguments 'simple-warning)))
    (restart-case (progn (%signal condition)
                         (let ((*print-escape* nil))
                           (format *error-output* "~&Warning: ~A~%" condition)))
      (muffle-warning () nil))
    nil))

(defmacro assert (test &optional places datum &rest arguments)
  `(loop (when ,test (return nil))
         (cerror "Retry the assertion." ,(or datum "The assertion ~S failed.")
                 ,@(if datum arguments (list `',test)))))

(defmacro check-type (place type &optional description)
  (let ((value (gensym "VALUE")))
    `(loop (let ((,value ,place))
             (when (typep ,value ',type) (return nil))
             (restart-case (error 'simple-type-error :datum ,value :expected-type ',type
                                                     :format-control "The value ~S of ~S is not of type ~S."
                                                     :format-arguments (list ,value ',place ',type))
               (store-value (new) :report "Store a new value." (setf ,place new)))))))

;;; Traps of the VLM

;;; Signals the condition of the trap CODE on OBJECT. When the error is
;;; resolved by USE-VALUE, its value is the result of the instruction that
;;; trapped.
(defun %trap-handler (code object)
  (restart-case
      (case code
        ((1) (error 'type-error :datum object :expected-type 'fixnum))
        ;; NIL traps only where a cons is required, as by RPLACA and RPLACD.
        ((2) (error 'type-error :datum object :expected-type (if (null object) 'cons 'list)))
        ((3) (error 'arithmetic-error :operation 'overflow :operands (list object)))
        ((4) (error 'division-by-zero :operands (list object)))
        ;; A call of an object that is no function and no function name.
        ((5) (if (or (symbolp object) (consp object))
                 (error 'undefined-function :name object)
                 (error 'type-error :datum object :expected-type '(or function symbol))))
        ((6) (error 'program-error))
        ((7) (error 'unbound-variable :name object))
        ((8) (error 'control-error))
        ((9) (error 'storage-condition))
        ((11) (error 'program-error))
        ((12) (error 'type-error :datum object :expected-type 'double-float))
        ((14) (error "An image is saved with special bindings in effect."))
        ;; Floating-point exceptions, with the first operand of the operation
        ;; (plan decision 2.20).
        ((15) (error 'floating-point-overflow :operands (list object)))
        ((16) (error 'floating-point-underflow :operands (list object)))
        ((17) (error 'division-by-zero :operands (list object)))
        ((18) (error 'floating-point-invalid-operation :operands (list object)))
        ;; An operand of an instruction that is a fixnum out of the range that
        ;; the instruction accepts, such as a selector of HEAP-SIZE.
        ((19) (error "~S is out of the range of an operand of the VLM." object))
        (t (error "Trap" code object)))
    (use-value (value) :report "Use a value in place of the result." value)))

(%set-trap-handler #'%trap-handler)

;;; The places of the slots of an unbound slot are reported as conditions.
(fset 'slot-value
      (lambda (instance name)
        (let ((value (%object-ref instance (%slot-index instance name))))
          (if (eq value (%unbound))
              (error 'unbound-slot :name name :instance instance)
              value))))

;;; The errors of arithmetic, signaled as conditions of their types.
(fset '%division-by-zero
      (lambda (dividend) (error 'division-by-zero :operation '/ :operands (list dividend 0))))
(fset '%not-a-number
      (lambda (object) (error 'type-error :datum object :expected-type 'number)))
