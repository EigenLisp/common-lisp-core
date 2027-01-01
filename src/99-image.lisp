;;;; 99-image.lisp
;;;; Images of Core.
;;;;
;;;; Copyright (c) 2026 The EigenLisp Contributors. MIT License.
;;;;
;;;; An image is saved from the top level, with no special bindings in effect.
;;;; The kernel started with the path of an image as its argument calls the
;;;; function saved with it, usually %REPL.

(defun save-image (path function)
  "Saves the heap to the file PATH, a string, as an image that starts by
calling FUNCTION with no arguments. Returns true when the image is written."
  ;; The local time zone is read again by the process that starts the image.
  (setq *%time-zone-rule* nil)
  ;; The environment set by (SETF GETENV) belongs to this process: the image
  ;; starts with that of the process that runs it. No dynamic frame, such as
  ;; that of UNWIND-PROTECT, may be in effect when the image is saved.
  (let ((table *%environment-table*))
    (setq *%environment-table* nil)
    (prog1 (%save-image (lambda ()
                          (%note-image-start)
                          (funcall function))
                        (%list-to-octets (append (%string-codes (%character-string path) 0) (list 0))))
      (setq *%environment-table* table))))

(defun %note-image-start ()
  "Records, as the image starts, the truename of the image, the second argument
of the command line, before the program can change the current directory."
  (let ((arguments (command-line-arguments)))
    (setq *image-pathname*
          (and (cdr arguments)
               (ignore-errors (truename (parse-native-namestring (second arguments))))))))

(defun save-image-and-quit (path function)
  "Saves an image to the file PATH, a string, that starts by calling FUNCTION,
and ends the program, with status 0 when the image is written. Called from a
form that the read-eval-print loop evaluates, it saves the image once that
form is abandoned, outside the special bindings of the loop."
  (throw '%save-image-request (list path function)))

;;; The extensions of EigenLisp, exported from the package EIGENLISP.
(let ((names (mapcar #'intern
                     '("SAVE-IMAGE" "SAVE-IMAGE-AND-QUIT" "*EVALUATOR-MODE*" "*IMAGE-PATHNAME*"
                       "*MODULE-PROVIDER-FUNCTIONS*" "QUIT" "WITH-FLOAT-TRAPS-MASKED"
                       ;; The system interface (36-system-interface.lisp).
                       "GETENV" "COMMAND-LINE-ARGUMENTS" "NATIVE-NAMESTRING" "PARSE-NATIVE-NAMESTRING"
                       "FILE-KIND" "DELETE-DIRECTORY" "CURRENT-DIRECTORY" "RUN-PROGRAM" "PROCESS" "PROCESSP"
                       "PROCESS-PID" "PROCESS-INPUT" "PROCESS-OUTPUT" "PROCESS-ERROR" "PROCESS-EXIT-CODE"
                       "PROCESS-ALIVE-P" "PROCESS-WAIT" "PROCESS-KILL" "*STDIN*" "*STDOUT*" "*STDERR*"))))
  (import names "EIGENLISP")
  (export names "EIGENLISP"))

;;; In the image, ENSURE-GENERIC-FUNCTION, DEFGENERIC and DEFMETHOD signal an
;;; error for a name of an ordinary function, of the standard or not (CLHS,
;;; ENSURE-GENERIC-FUNCTION; plan decision 2.17).
(setq *%standard-functions-become-generic* nil)
