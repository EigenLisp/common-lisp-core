;;;; loader.lisp
;;;; Loads the files of ansi-test into EigenLisp Core while Core is incomplete:
;;;; each form is read and evaluated on its own, a form that fails is recorded
;;;; and skipped, and after a reader error loading resumes at the next form
;;;; that begins a line.
;;;;
;;;; Copyright (c) 2026 The EigenLisp Contributors. MIT License.

(in-package :eigenlisp-system)

(defvar *ansi-root* nil "The directory of ansi-test, a namestring ending in a slash.")
(defvar *ansi-load-failures* nil "The forms that failed: lists (FILE NAME MESSAGE), newest first.")
(defvar *ansi-trace* nil "When true, the loader prints each form before it evaluates it.")

(defun ansi-path (name)
  "The namestring of the file NAME of ansi-test."
  (concatenate 'string *ansi-root* name))

(defun ansi-form-name (form)
  "A short name of FORM for the report."
  (if (consp form)
      (list (car form) (if (and (consp (cdr form)) (atom (cadr form))) (cadr form) '|...|))
      form))

(defun ansi-skip-blank (text start)
  "The index of the first character of TEXT from START that is neither
whitespace nor within a comment that begins with a semicolon."
  (let ((index start) (length (length text)))
    (loop (cond ((>= index length) (return index))
                ((member (char text index) '(#\Space #\Tab #\Newline #\Return #\Page)) (setq index (+ index 1)))
                ((char= (char text index) #\;)
                 (loop (when (or (>= index length) (char= (char text index) #\Newline)) (return))
                       (setq index (+ index 1))))
                (t (return index))))))

(defun ansi-next-form-start (text start)
  "The index of the first left parenthesis after START that begins a line of
TEXT, or NIL."
  (do ((index start (+ index 1)))
      ((>= index (- (length text) 1)) nil)
    (when (and (char= (char text index) #\Newline) (char= (char text (+ index 1)) #\())
      (return (+ index 1)))))

(defun ansi-note-failure (file form condition)
  (push (list file (ansi-form-name form) (ignore-errors (princ-to-string condition))) *ansi-load-failures*))

(defun ansi-load (name)
  "Loads the file NAME of ansi-test form by form; returns the number of forms
evaluated and the number that failed."
  (let* ((path (ansi-path name))
         (text (%octets-string (%read-whole-file path)))
         (*load-pathname* (pathname path))
         (*load-truename* (pathname path))
         (*package* *package*)
         (count 0)
         (failed 0))
    (let ((stream (make-string-input-stream text)) (eof (list :eof)))
      (loop (let* ((start (file-position stream))
                   (form (handler-case (read stream nil eof)
                           (error (condition)
                             (setq failed (+ failed 1))
                             (ansi-note-failure name :read-error condition)
                             ;; Reading resumes at the next form that begins a line.
                             (let ((next (ansi-next-form-start text (+ (ansi-skip-blank text start) 1))))
                               (if next (progn (file-position stream next) :skipped) eof))))))
              (cond ((eq form eof) (return))
                    ((eq form :skipped))
                    (t (setq count (+ count 1))
                       (when *ansi-trace*
                         (format t "~&EVAL ~A ~S~%" name (ansi-form-name form))
                         (finish-output))
                       (handler-case (eval form)
                         (error (condition)
                           (setq failed (+ failed 1))
                           (ansi-note-failure name form condition))))))))
    (values count failed)))

(defun ansi-file-forms (name)
  "The forms of the file NAME of ansi-test, read in CL-TEST."
  (let ((stream (make-string-input-stream (%octets-string (%read-whole-file (ansi-path name)))))
        (eof (list :eof))
        (forms nil)
        (*package* (find-package "CL-TEST")))
    (loop (let ((form (handler-case (read stream nil eof) (error () eof))))
            (when (eq form eof) (return (nreverse forms)))
            (push form forms)))))

(defun ansi-load-names (form directory)
  "The names of the files that FORM, a form of a load.lsp of ansi-test, loads,
relative to the root: by LOAD and COMPILE-AND-LOAD in DIRECTORY, and by
COMPILE-AND-LOAD* in auxiliary/. A load.lsp that FORM loads, such as
printer/format/load.lsp, gives the files it loads, whose names ansi-test
takes relative to the same DIRECTORY."
  (cond ((atom form) nil)
        ((and (member (car form) '(load compile-and-load) :test #'string-equal-symbol)
              (stringp (cadr form)))
         (let ((name (concatenate 'string directory (cadr form))))
           (if (and (>= (length name) 8) (string= (subseq name (- (length name) 8)) "load.lsp"))
               (mapcan (lambda (subform) (ansi-load-names subform directory)) (ansi-file-forms name))
               (list name))))
        ((and (string-equal-symbol (car form) 'compile-and-load*) (stringp (cadr form)))
         (list (concatenate 'string "auxiliary/" (cadr form))))
        (t (mapcan (lambda (subform) (ansi-load-names subform directory))
                   (remove-if-not #'consp form)))))

(defun string-equal-symbol (a b)
  (and (symbolp a) (symbolp b) (string= (symbol-name a) (symbol-name b))))
