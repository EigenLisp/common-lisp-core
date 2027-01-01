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

(defun %compile-toplevel-forms (forms)
  "Evaluates FORMS in order as top-level forms, and returns the values of the
last, or NIL when there are none."
  (let ((results (list nil)))
    (dolist (form forms (values-list results))
      (setq results (multiple-value-list (compile-toplevel-values form))))))

(defun compile-toplevel-values (form)
  "Evaluates the top-level FORM, as COMPILE-TOPLEVEL does, and returns the
values of the last form evaluated. The subforms of PROGN, of LOCALLY without
declarations and of EVAL-WHEN with the situation :EXECUTE are themselves
evaluated as top-level forms, one after another, as COMPILE-FILE processes
them (CLHS 3.2.3.1), so that a macro that one defines is in effect for the
next."
  (cond ((and (consp form) (eq (car form) 'progn))
         ;; A PROGN of no forms returns NIL (CLHS PROGN).
         (%compile-toplevel-forms (cdr form)))
        ((and (consp form) (eq (car form) 'locally)
              (not (and (consp (cadr form)) (eq (car (cadr form)) 'declare))))
         (%compile-toplevel-forms (cdr form)))
        ((and (consp form) (eq (car form) 'eval-when) (consp (cdr form)) (listp (cadr form)))
         ;; Outside COMPILE-FILE, only :EXECUTE (or EVAL) matters (CLHS EVAL-WHEN).
         (if (or (member :execute (cadr form)) (member 'eval (cadr form)))
             (%compile-toplevel-forms (cddr form))
             nil))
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
      ((declaration) (dolist (name arguments)
                       (pushnew name *%declarations*)
                       (%put-value name '%declaration-identifier t)))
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
  "Collects garbage and prints the octets of the heap in use (CLHS, ROOM): with
DETAIL NIL, only those; with :DEFAULT, also the size of the current space of the
dynamic space; with T, also its cap, set by the runtime option
--dynamic-space-size. The size grows as the program needs, up to the cap and
the limit of the host, whichever is lower (VLM draft 0, 4.2)."
  (%collect-garbage)
  (format t "~&The heap holds ~D octets~:[.~;~:* of a space of ~D octets.~]~%"
          (%heap-in-use) (and detail (%heap-size 0)))
  (when (eq detail t)
    (let ((cap (%heap-size 1)))
      (if (zerop cap)
          (format t "The space may grow up to the limit of the host.~%")
          (format t "The space may grow up to ~D octets, or the limit of the host if that is lower.~%"
                  cap))))
  (values))
(defun lisp-implementation-type ()
  "The name of the implementation (CLHS, LISP-IMPLEMENTATION-TYPE)."
  "EigenLisp")
(defun lisp-implementation-version ()
  "The version of EigenLisp Core, as its CHANGELOG.md records it (CLHS,
LISP-IMPLEMENTATION-VERSION)."
  "0.21.2")
(defun software-type ()
  "The operating system of the host (CLHS, SOFTWARE-TYPE)."
  (if (%host-windows-p) "Windows" "Linux"))
(defun machine-type ()
  "The instruction-set architecture of the host (CLHS, MACHINE-TYPE)."
  "X86-64")

;;; The banner

(defparameter *%banner-lines*
  '("  /  \\      \\ \\   _)   __| _)                     |    _)"
    " |    \\ \\ \\ /  |       _|   |   _` |   -_)    \\   |     | (_-<  _ \\"
    " |   / \\ \\_/   |  _)  ___| _| \\__, | \\___| _| _| ____| _| ___/ .__/"
    "\\_\\ /_/\\_\\   _/               ____/                           _|")
  "The lines of the banner that the REPL prints when it starts: (LAMBDA V):
EigenLisp, in the FIGlet font Small Shadow, by Glenn Chappell (1993), based on
the font Small. The font has no lambda; it is drawn in the style of the font.
The glyphs are set closer than FIGlet sets them, with the space between each
pair counted where the two come closest.")

(defun %print-banner (&key (logo t))
  "Prints the banner, when LOGO is true; the type and version of the
implementation, and what it is; and its copyright and license, as the headers
of its sources state them."
  (when logo
    (dolist (line *%banner-lines*)
      (write-line line))
    (terpri))
  (format t "~A ~A: Common Lisp for Scientific Computing~%~
             Copyright (c) 2026 The EigenLisp Contributors. MIT License.~%~%"
          (lisp-implementation-type) (lisp-implementation-version))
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
directory as *DEFAULT-PATHNAME-DEFAULTS*; prints the banner and the lines that
follow it, unless the command line has the argument --noinform, as SBCL's
does, or only those lines, with the argument --nologo; then reads, evaluates
and prints forms from the standard input until its end, and exits with status
0."
  (%reset-standard-input)
  (%reset-default-pathname-defaults)
  (let ((arguments (%command-line)))
    (unless (member "--noinform" arguments :test #'string=)
      (%print-banner :logo (not (member "--nologo" arguments :test #'string=)))))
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

(defun quit (&optional (status 0))
  "Ends the process with the exit status STATUS, without finishing output on
streams."
  (%halt status))
