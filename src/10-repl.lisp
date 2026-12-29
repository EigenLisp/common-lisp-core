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
(defun lisp-implementation-type ()
  "The name of the implementation (CLHS, LISP-IMPLEMENTATION-TYPE)."
  "EigenLisp")
(defun lisp-implementation-version ()
  "The version of EigenLisp Core, as its CHANGELOG.md records it (CLHS,
LISP-IMPLEMENTATION-VERSION)."
  "0.16.0")
(defun software-type ()
  "The operating system of the host (CLHS, SOFTWARE-TYPE)."
  (if (%host-windows-p) "Windows" "Linux"))
(defun machine-type ()
  "The instruction-set architecture of the host (CLHS, MACHINE-TYPE)."
  "X86-64")

;;; The banner

(defparameter *%banner-lines*
  '(" GF G4         4             G444F  8                 GF     8"
    " 8  MLI        @<            @K00H  0                 @<     0"
    "GK    8  @I O< MI    4       @<    88   O8O< O8I @I88F@<    88  GO88F@I8I"
    "@<   @8<  8 8   8    8       @888   8  @K L<@I4O<@K @<@<     8  @I4FH@K L<"
    "@<   8LI  L4K   8            @<     8  @< @<@K00H@< @<@<     8   008F@< @<"
    "MI  G8 8F @8<  GK    8       @I44FG484FM848<M844<@< @<@I44FG484F@44O<@848H"
    " 8  MH MH  0   @<    0       M000HM000H N0@< M00 MH MHM000HM000H 000 @<0H"
    " MH            0                        L8KH                         @<")
  "The lines of the banner that the REPL prints when it starts: (LAMBDA V):
EigenLisp, in the FIGlet font Small Mono 12, which caca2tlf of libcaca made
from a monospace bold typeface. Its characters are the block elements of
Unicode, U+2580 to U+259F, written here in ASCII so that the sources of Core
stay ASCII: a character from 0 to O stands for U+2580 plus its offset from 0
(see %BANNER-CHARACTER).")

(defun %banner-character (character)
  "The character of the banner that CHARACTER of *%BANNER-LINES* stands for."
  (if (char<= #\0 character #\O)
      (code-char (+ #x2580 (- (char-code character) (char-code #\0))))
      character))

(defun %print-banner ()
  "Prints the banner; the type and version of the implementation, and what it
is; and its copyright and license, as the headers of its sources state them."
  (dolist (line *%banner-lines*)
    (write-line (map 'string #'%banner-character line)))
  (format t "~%~A ~A: Common Lisp for Scientific Computing~%~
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
