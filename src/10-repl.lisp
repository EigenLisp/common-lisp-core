;;;; 10-repl.lisp
;;;; EVAL, LOAD of forms from a string, and the read-eval-print loop.
;;;;
;;;; Copyright (c) 2026 The EigenLisp Contributors. MIT License.
;;;;
;;;; EVAL compiles its form and runs the compiled code: Core has no evaluator
;;;; apart from the seed's, so *EVALUATOR-MODE* is :COMPILE only.

(defvar *evaluator-mode* :compile
  "How EVAL and the REPL evaluate forms: :COMPILE, the only mode of the proof
of concept.")

(defun eval (form)
  "Evaluates FORM in the null lexical environment."
  (compile-toplevel-values form))

;;; Like COMPILE-TOPLEVEL, but returns the values of the last form evaluated.
(defun compile-toplevel-values (form)
  (cond ((and (consp form) (eq (car form) 'progn))
         ;; A PROGN of no forms returns NIL (CLHS PROGN).
         (let ((results (list nil)))
           (dolist (subform (cdr form) (values-list results))
             (setq results (multiple-value-list (compile-toplevel-values subform))))))
        ((and (consp form) (symbolp (car form)) (not (%special-form-p (car form)))
              (get (car form) '%macro-function))
         (compile-toplevel-values (macroexpand-1 form)))
        (t (eval-compiled form))))

(defun compile (name &optional definition)
  "Compiles DEFINITION, a lambda expression, or the definition of NAME, and
stores it as the function of NAME when NAME is not NIL."
  (let ((function (if definition
                      (if (functionp definition) definition (compile-lambda definition))
                      (%fdefinition name))))
    (when name (%set-fdefinition name function))
    (values (or name function) nil nil)))

(defun constantp (form &optional environment)
  (cond ((consp form) (eq (car form) 'quote))
        ((symbolp form) (or (keywordp form) (member form '(nil t)) (and (get form 'constant) t)))
        (t t)))

(defun special-operator-p (symbol)
  "Whether SYMBOL names a special operator; a TYPE-ERROR for any other object."
  (unless (symbolp symbol) (error 'type-error :datum symbol :expected-type 'symbol))
  (and (member symbol '(block catch eval-when flet function go if labels let let* load-time-value
                        locally macrolet multiple-value-call multiple-value-prog1 progn progv quote
                        return-from setq symbol-macrolet tagbody the throw unwind-protect))
       t))

(defun macro-function (symbol &optional environment)
  "The macro function of SYMBOL in ENVIRONMENT: a local macro there, NIL when a
local function shadows SYMBOL, and otherwise its global macro function."
  (if environment (find-macro symbol environment) (get symbol '%macro-function)))
(defun (setf macro-function) (function symbol &optional environment)
  "Makes FUNCTION the global macro function of SYMBOL (CLHS, MACRO-FUNCTION)."
  (declare (ignore environment))
  (%define-macro symbol function)
  function)

;;; Proclamations (CLHS 3.8, PROCLAIM). The proclamations are recorded on the
;;; property lists of the names: SPECIAL, which the compiler obeys, and
;;; %PROCLAIMED-TYPE, %FTYPE and %INLINE, which it does not yet use. The
;;; qualities of OPTIMIZE are kept in *%OPTIMIZE*.

(defvar *%optimize* (list (cons 'speed 1) (cons 'safety 1) (cons 'debug 1) (cons 'space 1)
                          (cons 'compilation-speed 1))
  "The global qualities of OPTIMIZE, as an alist from quality to value.")
(defvar *%declarations* nil
  "The names proclaimed with DECLARATION.")

(defun %type-specifier-p (object)
  "True when OBJECT names a type known to Core."
  (ignore-errors (typep 0 object) t))

(defun proclaim (declaration-specifier)
  "Establishes DECLARATION-SPECIFIER globally."
  (let ((identifier (car declaration-specifier))
        (arguments (cdr declaration-specifier)))
    (case identifier
      ((special) (dolist (name arguments) (%put-value name '%special t)))
      ((type) (dolist (name (cdr arguments)) (%put-value name '%proclaimed-type (car arguments))))
      ((ftype) (dolist (name (cdr arguments)) (%put-value (%function-name-symbol name) '%ftype (car arguments))))
      ((inline notinline)
       (dolist (name arguments) (%put-value (%function-name-symbol name) '%inline identifier)))
      ((optimize)
       (dolist (quality arguments)
         (let* ((name (if (consp quality) (car quality) quality))
                (value (if (consp quality) (cadr quality) 3))
                (entry (assoc name *%optimize*)))
           (if entry (setf (cdr entry) value) (push (cons name value) *%optimize*)))))
      ((declaration) (dolist (name arguments) (pushnew name *%declarations*)))
      ((ignore ignorable dynamic-extent))
      (t (cond ((member identifier *%declarations*))
               ((%type-specifier-p identifier)
                (dolist (name arguments) (%put-value name '%proclaimed-type identifier)))
               (t (warn "Unknown declaration identifier ~S." identifier)))))
    nil))

(defun %function-name-symbol (name)
  "The symbol that holds the proclamations of the function NAME: NAME itself,
or for (SETF NAME) a symbol made for it."
  (if (consp name)
      (or (get (cadr name) '%setf-function-name)
          (let ((symbol (make-symbol (format nil "(SETF ~A)" (cadr name)))))
            (%put-value (cadr name) '%setf-function-name symbol)
            symbol))
      name))

(defmacro declaim (&rest declaration-specifiers)
  "Proclaims DECLARATION-SPECIFIERS, at compile time too."
  `(eval-when (:compile-toplevel :load-toplevel :execute)
     ,@(mapcar (lambda (specifier) `(proclaim ',specifier)) declaration-specifiers)))

(defun fdefinition (name)
  "The global function NAME. For a macro or a special operator, the standard
leaves the object returned to the implementation (CLHS, FDEFINITION): Core
returns a function that signals an error when called."
  (or (%fdefinition (%check-function-name name))
      (and (symbolp name) (or (macro-function name) (special-operator-p name))
           (lambda (&rest arguments)
             (declare (ignore arguments))
             (error "~S is a ~:[macro~;special operator~], not a function" name (special-operator-p name))))
      (error 'undefined-function :name name)))
(defun fmakunbound (name)
  "Removes the function or macro definition of NAME."
  (%set-fdefinition (%check-function-name name) nil)
  (when (symbolp name) (remprop name (quote %macro-function)))
  name)
(defun makunbound (symbol) (%object-set (%check-symbol symbol) 1 (%unbound)) symbol)
(defun room (&optional (detail :default))
  "Collects garbage and prints the octets of the heap in use (CLHS, ROOM)."
  (%collect-garbage)
  (format t "~&The heap holds ~D octets of ~D.~%" (%heap-in-use) 67108864)
  (values))
(defun lisp-implementation-type () "EigenLisp")
(defun lisp-implementation-version () "0.1.0 (proof of concept)")
(defun software-type () (if (%host-windows-p) "Windows" "Linux"))
(defun machine-type () "X86-64")

;;; The banner

(defparameter *%banner-lines*
  '(" BB7 BB7      BB7   BB7BB7"
    "BBrj LBB7     BB|   BB|LBB7"
    "BB|   LBB7    BB|   BB| BB|"
    "BB|   BBrBB7  LBB7 BBrj BB|"
    "LBB7 BBrjLBB7  LBBBBrj BBrj"
    " L=j L=j  L=j   L===j  L=j"
    ""
    "BBBBBBB7BB7 BBBBBB7 BBBBBBB7BBB7   BB7BB7     BB7BBBBBBB7BBBBBB7"
    "BBr====jBB|BBr====j BBr====jBBBB7  BB|BB|     BB|BBr====jBBr==BB7"
    "BBBBB7  BB|BB|  BBB7BBBBB7  BBrBB7 BB|BB|     BB|BBBBBBB7BBBBBBrj"
    "BBr==j  BB|BB|   BB|BBr==j  BB|LBB7BB|BB|     BB|L====BB|BBr===j"
    "BBBBBBB7BB|LBBBBBBrjBBBBBBB7BB| LBBBB|BBBBBBB7BB|BBBBBBB|BB|"
    "L======jL=j L=====j L======jL=j  L===jL======jL=jL======jL=j")
  "The lines of the banner that the REPL prints when it starts: the logo (LAMBDA
V) in parentheses, and the name EigenLisp, in the FIGlet font ANSI Shadow
(converted from a TheDraw font; its author is not recorded). The lambda is
drawn in the style of the font, which has none. The box-drawing characters
are written in ASCII and decoded by %BANNER-CHARACTER, so that the sources of
Core stay ASCII.")

(defun %banner-character (character)
  "The character of the banner that CHARACTER of *%BANNER-LINES* stands for."
  (case character
    (#\B (code-char #x2588))
    (#\7 (code-char #x2557))
    (#\r (code-char #x2554))
    (#\= (code-char #x2550))
    (#\| (code-char #x2551))
    (#\j (code-char #x255D))
    (#\L (code-char #x255A))
    (t character)))

(defun %print-banner ()
  "Prints the banner, and the type and version of the implementation."
  (dolist (line *%banner-lines*)
    (write-line (map 'string #'%banner-character line)))
  (format t "~%~A ~A~%~%" (lisp-implementation-type) (lisp-implementation-version))
  (finish-output))

;;; The read-eval-print loop

(defvar * nil)
(defvar ** nil)
(defvar *** nil)
(defvar + nil)
(defvar ++ nil)
(defvar +++ nil)
(defvar / nil)
(defvar // nil)
(defvar /// nil)
(defvar - nil)

(defun %reset-standard-input ()
  "Discards the input buffered when the image was saved."
  (%discard-input)
  (setq *reader-pushback* nil))

(defvar *repl-quiet* nil
  "When true, the REPL prints no prompt and no values, and an error that no
handler resolves ends the program with status 1: the REPL runs a script.")

(defun %repl ()
  "Discards the input buffered when the image was saved, and takes the current
directory as *DEFAULT-PATHNAME-DEFAULTS*; prints the banner, unless the command
line has the argument --noinform, as SBCL's does; then reads, evaluates and
prints forms from the standard input until its end, and exits with status 0."
  (%reset-standard-input)
  (%reset-default-pathname-defaults)
  (unless (member "--noinform" (%command-line) :test #'string=)
    (%print-banner))
  (setq *package* (find-package "COMMON-LISP-USER"))
  (loop
    ;; A request of SAVE-IMAGE-AND-QUIT is carried out here, where no special
    ;; binding is in effect.
    (let ((request (catch '%save-image-request (%repl-step) nil)))
      (when request (%halt (if (save-image (first request) (second request)) 0 1))))))

(defun %repl-step ()
  "Reads, evaluates and prints one form of the standard input."
  (restart-case
      (progn
        (unless *repl-quiet* (fresh-line) (write-string "* "))
        (let ((form (read nil nil (%unbound))))
          (when (%end-of-input-p form) (unless *repl-quiet* (terpri)) (%halt 0))
          (setq - form)
          (let ((values (let ((*debugger-hook* (if *repl-quiet* #'%script-debugger-hook nil)))
                          (multiple-value-list (eval form)))))
            (setq +++ ++ ++ + + -)
            (setq /// // // / / values)
            (setq *** ** ** * * (car values))
            (unless *repl-quiet*
              (dolist (value values) (prin1 value) (terpri))))))
    (abort () :report "Return to the top level." nil)))

;;; In a script, an error that no handler resolves ends the program.
(defun %script-debugger-hook (condition hook)
  (format *error-output* "~&Error: ~A~%" (%condition-report condition))
  (%halt 1))

(defun quit (&optional (status 0)) (%halt status))
