;;;; 05-packages.lisp
;;;; Packages.
;;;;
;;;; Copyright (c) 2026 The EigenLisp Contributors. MIT License.
;;;;
;;;; A package is a structure of type PACKAGE. Its symbols are kept in two
;;;; tables keyed by name: the internal and the external symbols. The fifth
;;;; slot of a symbol holds its home package.
;;;;
;;;; Until the reader of Core replaces the reader of the seed (06-reader.lisp),
;;;; the source of Core is read by the seed, which interns every symbol in its
;;;; own table, and writes keywords with a leading colon in their names. The
;;;; packages are made from that table when the reader of Core takes over:
;;;; see %INITIALIZE-PACKAGES.

(defparameter *common-lisp-names*
  (quote ("&ALLOW-OTHER-KEYS" "&AUX" "&BODY" "&ENVIRONMENT" "&KEY" "&OPTIONAL" "&REST" "&WHOLE"
          "*" "**" "***" "*BREAK-ON-SIGNALS*" "*COMPILE-FILE-PATHNAME*"
          "*COMPILE-FILE-TRUENAME*" "*COMPILE-PRINT*" "*COMPILE-VERBOSE*" "*DEBUG-IO*"
          "*DEBUGGER-HOOK*" "*DEFAULT-PATHNAME-DEFAULTS*" "*ERROR-OUTPUT*" "*FEATURES*"
          "*GENSYM-COUNTER*" "*LOAD-PATHNAME*" "*LOAD-PRINT*" "*LOAD-TRUENAME*" "*LOAD-VERBOSE*"
          "*MACROEXPAND-HOOK*" "*MODULES*" "*PACKAGE*" "*PRINT-ARRAY*" "*PRINT-BASE*"
          "*PRINT-CASE*" "*PRINT-CIRCLE*" "*PRINT-ESCAPE*" "*PRINT-GENSYM*" "*PRINT-LENGTH*"
          "*PRINT-LEVEL*" "*PRINT-LINES*" "*PRINT-MISER-WIDTH*" "*PRINT-PPRINT-DISPATCH*"
          "*PRINT-PRETTY*" "*PRINT-RADIX*" "*PRINT-READABLY*" "*PRINT-RIGHT-MARGIN*"
          "*QUERY-IO*" "*RANDOM-STATE*" "*READ-BASE*" "*READ-DEFAULT-FLOAT-FORMAT*"
          "*READ-EVAL*" "*READ-SUPPRESS*" "*READTABLE*" "*STANDARD-INPUT*" "*STANDARD-OUTPUT*"
          "*TERMINAL-IO*" "*TRACE-OUTPUT*" "+" "++" "+++" "-" "/" "//" "///" "/=" "1+" "1-" "<"
          "<=" "=" ">" ">=" "ABORT" "ABS" "ACONS" "ACOS" "ACOSH" "ADD-METHOD" "ADJOIN"
          "ADJUST-ARRAY" "ADJUSTABLE-ARRAY-P" "ALLOCATE-INSTANCE" "ALPHA-CHAR-P" "ALPHANUMERICP"
          "AND" "APPEND" "APPLY" "APROPOS" "APROPOS-LIST" "AREF" "ARITHMETIC-ERROR"
          "ARITHMETIC-ERROR-OPERANDS" "ARITHMETIC-ERROR-OPERATION" "ARRAY" "ARRAY-DIMENSION"
          "ARRAY-DIMENSION-LIMIT" "ARRAY-DIMENSIONS" "ARRAY-DISPLACEMENT" "ARRAY-ELEMENT-TYPE"
          "ARRAY-HAS-FILL-POINTER-P" "ARRAY-IN-BOUNDS-P" "ARRAY-RANK" "ARRAY-RANK-LIMIT"
          "ARRAY-ROW-MAJOR-INDEX" "ARRAY-TOTAL-SIZE" "ARRAY-TOTAL-SIZE-LIMIT" "ARRAYP" "ASH"
          "ASIN" "ASINH" "ASSERT" "ASSOC" "ASSOC-IF" "ASSOC-IF-NOT" "ATAN" "ATANH" "ATOM"
          "BASE-CHAR" "BASE-STRING" "BIGNUM" "BIT" "BIT-AND" "BIT-ANDC1" "BIT-ANDC2" "BIT-EQV"
          "BIT-IOR" "BIT-NAND" "BIT-NOR" "BIT-NOT" "BIT-ORC1" "BIT-ORC2" "BIT-VECTOR"
          "BIT-VECTOR-P" "BIT-XOR" "BLOCK" "BOOLE" "BOOLE-1" "BOOLE-2" "BOOLE-AND" "BOOLE-ANDC1"
          "BOOLE-ANDC2" "BOOLE-C1" "BOOLE-C2" "BOOLE-CLR" "BOOLE-EQV" "BOOLE-IOR" "BOOLE-NAND"
          "BOOLE-NOR" "BOOLE-ORC1" "BOOLE-ORC2" "BOOLE-SET" "BOOLE-XOR" "BOOLEAN" "BOTH-CASE-P"
          "BOUNDP" "BREAK" "BROADCAST-STREAM" "BROADCAST-STREAM-STREAMS" "BUILT-IN-CLASS"
          "BUTLAST" "BYTE" "BYTE-POSITION" "BYTE-SIZE" "CAAAAR" "CAAADR" "CAAAR" "CAADAR"
          "CAADDR" "CAADR" "CAAR" "CADAAR" "CADADR" "CADAR" "CADDAR" "CADDDR" "CADDR" "CADR"
          "CALL-ARGUMENTS-LIMIT" "CALL-METHOD" "CALL-NEXT-METHOD" "CAR" "CASE" "CATCH" "CCASE"
          "CDAAAR" "CDAADR" "CDAAR" "CDADAR" "CDADDR" "CDADR" "CDAR" "CDDAAR" "CDDADR" "CDDAR"
          "CDDDAR" "CDDDDR" "CDDDR" "CDDR" "CDR" "CEILING" "CELL-ERROR" "CELL-ERROR-NAME"
          "CERROR" "CHANGE-CLASS" "CHAR" "CHAR-CODE" "CHAR-CODE-LIMIT" "CHAR-DOWNCASE"
          "CHAR-EQUAL" "CHAR-GREATERP" "CHAR-INT" "CHAR-LESSP" "CHAR-NAME" "CHAR-NOT-EQUAL"
          "CHAR-NOT-GREATERP" "CHAR-NOT-LESSP" "CHAR-UPCASE" "CHAR/=" "CHAR<" "CHAR<=" "CHAR="
          "CHAR>" "CHAR>=" "CHARACTER" "CHARACTERP" "CHECK-TYPE" "CIS" "CLASS" "CLASS-NAME"
          "CLASS-OF" "CLEAR-INPUT" "CLEAR-OUTPUT" "CLOSE" "CLRHASH" "CODE-CHAR" "COERCE"
          "COMPILATION-SPEED" "COMPILE" "COMPILE-FILE" "COMPILE-FILE-PATHNAME"
          "COMPILED-FUNCTION" "COMPILED-FUNCTION-P" "COMPILER-MACRO" "COMPILER-MACRO-FUNCTION"
          "COMPLEMENT" "COMPLEX" "COMPLEXP" "COMPUTE-APPLICABLE-METHODS" "COMPUTE-RESTARTS"
          "CONCATENATE" "CONCATENATED-STREAM" "CONCATENATED-STREAM-STREAMS" "COND" "CONDITION"
          "CONJUGATE" "CONS" "CONSP" "CONSTANTLY" "CONSTANTP" "CONTINUE" "CONTROL-ERROR"
          "COPY-ALIST" "COPY-LIST" "COPY-PPRINT-DISPATCH" "COPY-READTABLE" "COPY-SEQ"
          "COPY-STRUCTURE" "COPY-SYMBOL" "COPY-TREE" "COS" "COSH" "COUNT" "COUNT-IF"
          "COUNT-IF-NOT" "CTYPECASE" "DEBUG" "DECF" "DECLAIM" "DECLARATION" "DECLARE"
          "DECODE-FLOAT" "DECODE-UNIVERSAL-TIME" "DEFCLASS" "DEFCONSTANT" "DEFGENERIC"
          "DEFINE-COMPILER-MACRO" "DEFINE-CONDITION" "DEFINE-METHOD-COMBINATION"
          "DEFINE-MODIFY-MACRO" "DEFINE-SETF-EXPANDER" "DEFINE-SYMBOL-MACRO" "DEFMACRO"
          "DEFMETHOD" "DEFPACKAGE" "DEFPARAMETER" "DEFSETF" "DEFSTRUCT" "DEFTYPE" "DEFUN"
          "DEFVAR" "DELETE" "DELETE-DUPLICATES" "DELETE-FILE" "DELETE-IF" "DELETE-IF-NOT"
          "DELETE-PACKAGE" "DENOMINATOR" "DEPOSIT-FIELD" "DESCRIBE" "DESCRIBE-OBJECT"
          "DESTRUCTURING-BIND" "DIGIT-CHAR" "DIGIT-CHAR-P" "DIRECTORY" "DIRECTORY-NAMESTRING"
          "DISASSEMBLE" "DIVISION-BY-ZERO" "DO" "DO*" "DO-ALL-SYMBOLS" "DO-EXTERNAL-SYMBOLS"
          "DO-SYMBOLS" "DOCUMENTATION" "DOLIST" "DOTIMES" "DOUBLE-FLOAT" "DOUBLE-FLOAT-EPSILON"
          "DOUBLE-FLOAT-NEGATIVE-EPSILON" "DPB" "DRIBBLE" "DYNAMIC-EXTENT" "ECASE" "ECHO-STREAM"
          "ECHO-STREAM-INPUT-STREAM" "ECHO-STREAM-OUTPUT-STREAM" "ED" "EIGHTH" "ELT"
          "ENCODE-UNIVERSAL-TIME" "END-OF-FILE" "ENDP" "ENOUGH-NAMESTRING"
          "ENSURE-DIRECTORIES-EXIST" "ENSURE-GENERIC-FUNCTION" "EQ" "EQL" "EQUAL" "EQUALP"
          "ERROR" "ETYPECASE" "EVAL" "EVAL-WHEN" "EVENP" "EVERY" "EXP" "EXPORT" "EXPT"
          "EXTENDED-CHAR" "FBOUNDP" "FCEILING" "FDEFINITION" "FFLOOR" "FIFTH" "FILE-AUTHOR"
          "FILE-ERROR" "FILE-ERROR-PATHNAME" "FILE-LENGTH" "FILE-NAMESTRING" "FILE-POSITION"
          "FILE-STREAM" "FILE-STRING-LENGTH" "FILE-WRITE-DATE" "FILL" "FILL-POINTER" "FIND"
          "FIND-ALL-SYMBOLS" "FIND-CLASS" "FIND-IF" "FIND-IF-NOT" "FIND-METHOD" "FIND-PACKAGE"
          "FIND-RESTART" "FIND-SYMBOL" "FINISH-OUTPUT" "FIRST" "FIXNUM" "FLET" "FLOAT"
          "FLOAT-DIGITS" "FLOAT-PRECISION" "FLOAT-RADIX" "FLOAT-SIGN" "FLOATING-POINT-INEXACT"
          "FLOATING-POINT-INVALID-OPERATION" "FLOATING-POINT-OVERFLOW"
          "FLOATING-POINT-UNDERFLOW" "FLOATP" "FLOOR" "FMAKUNBOUND" "FORCE-OUTPUT" "FORMAT"
          "FORMATTER" "FOURTH" "FRESH-LINE" "FROUND" "FTRUNCATE" "FTYPE" "FUNCALL" "FUNCTION"
          "FUNCTION-KEYWORDS" "FUNCTION-LAMBDA-EXPRESSION" "FUNCTIONP" "GCD" "GENERIC-FUNCTION"
          "GENSYM" "GENTEMP" "GET" "GET-DECODED-TIME" "GET-DISPATCH-MACRO-CHARACTER"
          "GET-INTERNAL-REAL-TIME" "GET-INTERNAL-RUN-TIME" "GET-MACRO-CHARACTER"
          "GET-OUTPUT-STREAM-STRING" "GET-PROPERTIES" "GET-SETF-EXPANSION" "GET-UNIVERSAL-TIME"
          "GETF" "GETHASH" "GO" "GRAPHIC-CHAR-P" "HANDLER-BIND" "HANDLER-CASE" "HASH-TABLE"
          "HASH-TABLE-COUNT" "HASH-TABLE-P" "HASH-TABLE-REHASH-SIZE"
          "HASH-TABLE-REHASH-THRESHOLD" "HASH-TABLE-SIZE" "HASH-TABLE-TEST" "HOST-NAMESTRING"
          "IDENTITY" "IF" "IGNORABLE" "IGNORE" "IGNORE-ERRORS" "IMAGPART" "IMPORT" "IN-PACKAGE"
          "INCF" "INITIALIZE-INSTANCE" "INLINE" "INPUT-STREAM-P" "INSPECT" "INTEGER"
          "INTEGER-DECODE-FLOAT" "INTEGER-LENGTH" "INTEGERP" "INTERACTIVE-STREAM-P" "INTERN"
          "INTERNAL-TIME-UNITS-PER-SECOND" "INTERSECTION" "INVALID-METHOD-ERROR"
          "INVOKE-DEBUGGER" "INVOKE-RESTART" "INVOKE-RESTART-INTERACTIVELY" "ISQRT" "KEYWORD"
          "KEYWORDP" "LABELS" "LAMBDA" "LAMBDA-LIST-KEYWORDS" "LAMBDA-PARAMETERS-LIMIT" "LAST"
          "LCM" "LDB" "LDB-TEST" "LDIFF" "LEAST-NEGATIVE-DOUBLE-FLOAT"
          "LEAST-NEGATIVE-LONG-FLOAT" "LEAST-NEGATIVE-NORMALIZED-DOUBLE-FLOAT"
          "LEAST-NEGATIVE-NORMALIZED-LONG-FLOAT" "LEAST-NEGATIVE-NORMALIZED-SHORT-FLOAT"
          "LEAST-NEGATIVE-NORMALIZED-SINGLE-FLOAT" "LEAST-NEGATIVE-SHORT-FLOAT"
          "LEAST-NEGATIVE-SINGLE-FLOAT" "LEAST-POSITIVE-DOUBLE-FLOAT"
          "LEAST-POSITIVE-LONG-FLOAT" "LEAST-POSITIVE-NORMALIZED-DOUBLE-FLOAT"
          "LEAST-POSITIVE-NORMALIZED-LONG-FLOAT" "LEAST-POSITIVE-NORMALIZED-SHORT-FLOAT"
          "LEAST-POSITIVE-NORMALIZED-SINGLE-FLOAT" "LEAST-POSITIVE-SHORT-FLOAT"
          "LEAST-POSITIVE-SINGLE-FLOAT" "LENGTH" "LET" "LET*" "LISP-IMPLEMENTATION-TYPE"
          "LISP-IMPLEMENTATION-VERSION" "LIST" "LIST*" "LIST-ALL-PACKAGES" "LIST-LENGTH"
          "LISTEN" "LISTP" "LOAD" "LOAD-LOGICAL-PATHNAME-TRANSLATIONS" "LOAD-TIME-VALUE"
          "LOCALLY" "LOG" "LOGAND" "LOGANDC1" "LOGANDC2" "LOGBITP" "LOGCOUNT" "LOGEQV"
          "LOGICAL-PATHNAME" "LOGICAL-PATHNAME-TRANSLATIONS" "LOGIOR" "LOGNAND" "LOGNOR"
          "LOGNOT" "LOGORC1" "LOGORC2" "LOGTEST" "LOGXOR" "LONG-FLOAT" "LONG-FLOAT-EPSILON"
          "LONG-FLOAT-NEGATIVE-EPSILON" "LONG-SITE-NAME" "LOOP" "LOOP-FINISH" "LOWER-CASE-P"
          "MACHINE-INSTANCE" "MACHINE-TYPE" "MACHINE-VERSION" "MACRO-FUNCTION" "MACROEXPAND"
          "MACROEXPAND-1" "MACROLET" "MAKE-ARRAY" "MAKE-BROADCAST-STREAM"
          "MAKE-CONCATENATED-STREAM" "MAKE-CONDITION" "MAKE-DISPATCH-MACRO-CHARACTER"
          "MAKE-ECHO-STREAM" "MAKE-HASH-TABLE" "MAKE-INSTANCE" "MAKE-INSTANCES-OBSOLETE"
          "MAKE-LIST" "MAKE-LOAD-FORM" "MAKE-LOAD-FORM-SAVING-SLOTS" "MAKE-METHOD"
          "MAKE-PACKAGE" "MAKE-PATHNAME" "MAKE-RANDOM-STATE" "MAKE-SEQUENCE" "MAKE-STRING"
          "MAKE-STRING-INPUT-STREAM" "MAKE-STRING-OUTPUT-STREAM" "MAKE-SYMBOL"
          "MAKE-SYNONYM-STREAM" "MAKE-TWO-WAY-STREAM" "MAKUNBOUND" "MAP" "MAP-INTO" "MAPC"
          "MAPCAN" "MAPCAR" "MAPCON" "MAPHASH" "MAPL" "MAPLIST" "MASK-FIELD" "MAX" "MEMBER"
          "MEMBER-IF" "MEMBER-IF-NOT" "MERGE" "MERGE-PATHNAMES" "METHOD" "METHOD-COMBINATION"
          "METHOD-COMBINATION-ERROR" "METHOD-QUALIFIERS" "MIN" "MINUSP" "MISMATCH" "MOD"
          "MOST-NEGATIVE-DOUBLE-FLOAT" "MOST-NEGATIVE-FIXNUM" "MOST-NEGATIVE-LONG-FLOAT"
          "MOST-NEGATIVE-SHORT-FLOAT" "MOST-NEGATIVE-SINGLE-FLOAT" "MOST-POSITIVE-DOUBLE-FLOAT"
          "MOST-POSITIVE-FIXNUM" "MOST-POSITIVE-LONG-FLOAT" "MOST-POSITIVE-SHORT-FLOAT"
          "MOST-POSITIVE-SINGLE-FLOAT" "MUFFLE-WARNING" "MULTIPLE-VALUE-BIND"
          "MULTIPLE-VALUE-CALL" "MULTIPLE-VALUE-LIST" "MULTIPLE-VALUE-PROG1"
          "MULTIPLE-VALUE-SETQ" "MULTIPLE-VALUES-LIMIT" "NAME-CHAR" "NAMESTRING" "NBUTLAST"
          "NCONC" "NEXT-METHOD-P" "NIL" "NINTERSECTION" "NINTH" "NO-APPLICABLE-METHOD"
          "NO-NEXT-METHOD" "NOT" "NOTANY" "NOTEVERY" "NOTINLINE" "NRECONC" "NREVERSE"
          "NSET-DIFFERENCE" "NSET-EXCLUSIVE-OR" "NSTRING-CAPITALIZE" "NSTRING-DOWNCASE"
          "NSTRING-UPCASE" "NSUBLIS" "NSUBST" "NSUBST-IF" "NSUBST-IF-NOT" "NSUBSTITUTE"
          "NSUBSTITUTE-IF" "NSUBSTITUTE-IF-NOT" "NTH" "NTH-VALUE" "NTHCDR" "NULL" "NUMBER"
          "NUMBERP" "NUMERATOR" "NUNION" "ODDP" "OPEN" "OPEN-STREAM-P" "OPTIMIZE" "OR"
          "OTHERWISE" "OUTPUT-STREAM-P" "PACKAGE" "PACKAGE-ERROR" "PACKAGE-ERROR-PACKAGE"
          "PACKAGE-NAME" "PACKAGE-NICKNAMES" "PACKAGE-SHADOWING-SYMBOLS" "PACKAGE-USE-LIST"
          "PACKAGE-USED-BY-LIST" "PACKAGEP" "PAIRLIS" "PARSE-ERROR" "PARSE-INTEGER"
          "PARSE-NAMESTRING" "PATHNAME" "PATHNAME-DEVICE" "PATHNAME-DIRECTORY" "PATHNAME-HOST"
          "PATHNAME-MATCH-P" "PATHNAME-NAME" "PATHNAME-TYPE" "PATHNAME-VERSION" "PATHNAMEP"
          "PEEK-CHAR" "PHASE" "PI" "PLUSP" "POP" "POSITION" "POSITION-IF" "POSITION-IF-NOT"
          "PPRINT" "PPRINT-DISPATCH" "PPRINT-EXIT-IF-LIST-EXHAUSTED" "PPRINT-FILL"
          "PPRINT-INDENT" "PPRINT-LINEAR" "PPRINT-LOGICAL-BLOCK" "PPRINT-NEWLINE" "PPRINT-POP"
          "PPRINT-TAB" "PPRINT-TABULAR" "PRIN1" "PRIN1-TO-STRING" "PRINC" "PRINC-TO-STRING"
          "PRINT" "PRINT-NOT-READABLE" "PRINT-NOT-READABLE-OBJECT" "PRINT-OBJECT"
          "PRINT-UNREADABLE-OBJECT" "PROBE-FILE" "PROCLAIM" "PROG" "PROG*" "PROG1" "PROG2"
          "PROGN" "PROGRAM-ERROR" "PROGV" "PROVIDE" "PSETF" "PSETQ" "PUSH" "PUSHNEW" "QUOTE"
          "RANDOM" "RANDOM-STATE" "RANDOM-STATE-P" "RASSOC" "RASSOC-IF" "RASSOC-IF-NOT" "RATIO"
          "RATIONAL" "RATIONALIZE" "RATIONALP" "READ" "READ-BYTE" "READ-CHAR"
          "READ-CHAR-NO-HANG" "READ-DELIMITED-LIST" "READ-FROM-STRING" "READ-LINE"
          "READ-PRESERVING-WHITESPACE" "READ-SEQUENCE" "READER-ERROR" "READTABLE"
          "READTABLE-CASE" "READTABLEP" "REAL" "REALP" "REALPART" "REDUCE"
          "REINITIALIZE-INSTANCE" "REM" "REMF" "REMHASH" "REMOVE" "REMOVE-DUPLICATES"
          "REMOVE-IF" "REMOVE-IF-NOT" "REMOVE-METHOD" "REMPROP" "RENAME-FILE" "RENAME-PACKAGE"
          "REPLACE" "REQUIRE" "REST" "RESTART" "RESTART-BIND" "RESTART-CASE" "RESTART-NAME"
          "RETURN" "RETURN-FROM" "REVAPPEND" "REVERSE" "ROOM" "ROTATEF" "ROUND" "ROW-MAJOR-AREF"
          "RPLACA" "RPLACD" "SAFETY" "SATISFIES" "SBIT" "SCALE-FLOAT" "SCHAR" "SEARCH" "SECOND"
          "SEQUENCE" "SERIOUS-CONDITION" "SET" "SET-DIFFERENCE" "SET-DISPATCH-MACRO-CHARACTER"
          "SET-EXCLUSIVE-OR" "SET-MACRO-CHARACTER" "SET-PPRINT-DISPATCH" "SET-SYNTAX-FROM-CHAR"
          "SETF" "SETQ" "SEVENTH" "SHADOW" "SHADOWING-IMPORT" "SHARED-INITIALIZE" "SHIFTF"
          "SHORT-FLOAT" "SHORT-FLOAT-EPSILON" "SHORT-FLOAT-NEGATIVE-EPSILON" "SHORT-SITE-NAME"
          "SIGNAL" "SIGNED-BYTE" "SIGNUM" "SIMPLE-ARRAY" "SIMPLE-BASE-STRING"
          "SIMPLE-BIT-VECTOR" "SIMPLE-BIT-VECTOR-P" "SIMPLE-CONDITION"
          "SIMPLE-CONDITION-FORMAT-ARGUMENTS" "SIMPLE-CONDITION-FORMAT-CONTROL" "SIMPLE-ERROR"
          "SIMPLE-STRING" "SIMPLE-STRING-P" "SIMPLE-TYPE-ERROR" "SIMPLE-VECTOR"
          "SIMPLE-VECTOR-P" "SIMPLE-WARNING" "SIN" "SINGLE-FLOAT" "SINGLE-FLOAT-EPSILON"
          "SINGLE-FLOAT-NEGATIVE-EPSILON" "SINH" "SIXTH" "SLEEP" "SLOT-BOUNDP" "SLOT-EXISTS-P"
          "SLOT-MAKUNBOUND" "SLOT-MISSING" "SLOT-UNBOUND" "SLOT-VALUE" "SOFTWARE-TYPE"
          "SOFTWARE-VERSION" "SOME" "SORT" "SPACE" "SPECIAL" "SPECIAL-OPERATOR-P" "SPEED" "SQRT"
          "STABLE-SORT" "STANDARD" "STANDARD-CHAR" "STANDARD-CHAR-P" "STANDARD-CLASS"
          "STANDARD-GENERIC-FUNCTION" "STANDARD-METHOD" "STANDARD-OBJECT" "STEP"
          "STORAGE-CONDITION" "STORE-VALUE" "STREAM" "STREAM-ELEMENT-TYPE" "STREAM-ERROR"
          "STREAM-ERROR-STREAM" "STREAM-EXTERNAL-FORMAT" "STREAMP" "STRING" "STRING-CAPITALIZE"
          "STRING-DOWNCASE" "STRING-EQUAL" "STRING-GREATERP" "STRING-LEFT-TRIM" "STRING-LESSP"
          "STRING-NOT-EQUAL" "STRING-NOT-GREATERP" "STRING-NOT-LESSP" "STRING-RIGHT-TRIM"
          "STRING-STREAM" "STRING-TRIM" "STRING-UPCASE" "STRING/=" "STRING<" "STRING<="
          "STRING=" "STRING>" "STRING>=" "STRINGP" "STRUCTURE" "STRUCTURE-CLASS"
          "STRUCTURE-OBJECT" "STYLE-WARNING" "SUBLIS" "SUBSEQ" "SUBSETP" "SUBST" "SUBST-IF"
          "SUBST-IF-NOT" "SUBSTITUTE" "SUBSTITUTE-IF" "SUBSTITUTE-IF-NOT" "SUBTYPEP" "SVREF"
          "SXHASH" "SYMBOL" "SYMBOL-FUNCTION" "SYMBOL-MACROLET" "SYMBOL-NAME" "SYMBOL-PACKAGE"
          "SYMBOL-PLIST" "SYMBOL-VALUE" "SYMBOLP" "SYNONYM-STREAM" "SYNONYM-STREAM-SYMBOL" "T"
          "TAGBODY" "TAILP" "TAN" "TANH" "TENTH" "TERPRI" "THE" "THIRD" "THROW" "TIME" "TRACE"
          "TRANSLATE-LOGICAL-PATHNAME" "TRANSLATE-PATHNAME" "TREE-EQUAL" "TRUENAME" "TRUNCATE"
          "TWO-WAY-STREAM" "TWO-WAY-STREAM-INPUT-STREAM" "TWO-WAY-STREAM-OUTPUT-STREAM" "TYPE"
          "TYPE-ERROR" "TYPE-ERROR-DATUM" "TYPE-ERROR-EXPECTED-TYPE" "TYPE-OF" "TYPECASE"
          "TYPEP" "UNBOUND-SLOT" "UNBOUND-SLOT-INSTANCE" "UNBOUND-VARIABLE" "UNDEFINED-FUNCTION"
          "UNEXPORT" "UNINTERN" "UNION" "UNLESS" "UNREAD-CHAR" "UNSIGNED-BYTE" "UNTRACE"
          "UNUSE-PACKAGE" "UNWIND-PROTECT" "UPDATE-INSTANCE-FOR-DIFFERENT-CLASS"
          "UPDATE-INSTANCE-FOR-REDEFINED-CLASS" "UPGRADED-ARRAY-ELEMENT-TYPE"
          "UPGRADED-COMPLEX-PART-TYPE" "UPPER-CASE-P" "USE-PACKAGE" "USE-VALUE"
          "USER-HOMEDIR-PATHNAME" "VALUES" "VALUES-LIST" "VARIABLE" "VECTOR" "VECTOR-POP"
          "VECTOR-PUSH" "VECTOR-PUSH-EXTEND" "VECTORP" "WARN" "WARNING" "WHEN" "WILD-PATHNAME-P"
          "WITH-ACCESSORS" "WITH-COMPILATION-UNIT" "WITH-CONDITION-RESTARTS"
          "WITH-HASH-TABLE-ITERATOR" "WITH-INPUT-FROM-STRING" "WITH-OPEN-FILE"
          "WITH-OPEN-STREAM" "WITH-OUTPUT-TO-STRING" "WITH-PACKAGE-ITERATOR"
          "WITH-SIMPLE-RESTART" "WITH-SLOTS" "WITH-STANDARD-IO-SYNTAX" "WRITE" "WRITE-BYTE"
          "WRITE-CHAR" "WRITE-LINE" "WRITE-SEQUENCE" "WRITE-STRING" "WRITE-TO-STRING" "Y-OR-N-P"
          "YES-OR-NO-P" "ZEROP"))
  "The names of the 978 external symbols of the package COMMON-LISP.")

;;; Packages

(defvar *package-registry* (make-hash-table :test 'equal)
  "The packages, by name and nickname.")
(defvar *package* nil "The current package.")
(defvar *keyword-package* nil "The package KEYWORD.")

(defun %make-package-object (name nicknames)
  (let ((package (%make-structure 'package 7)))
    (%structure-set package 0 name)
    (%structure-set package 1 nicknames)
    (%structure-set package 2 (make-hash-table :test 'equal))
    (%structure-set package 3 (make-hash-table :test 'equal))
    (%structure-set package 4 nil)
    (%structure-set package 5 nil)
    (%structure-set package 6 nil)
    package))
(defun packagep (object) (eq (%structure-type object) 'package))
(defun package-name (package) (%structure-ref (%package package) 0))
(defun package-nicknames (package) (%structure-ref (%package package) 1))
(defun %package-internals (package) (%structure-ref package 2))
(defun %package-externals (package) (%structure-ref package 3))
(defun package-use-list (package) (%structure-ref (%package package) 4))
(defun package-used-by-list (package) (%structure-ref (%package package) 5))
(defun package-shadowing-symbols (package) (%structure-ref (%package package) 6))

(defun find-package (designator)
  "The package named by DESIGNATOR, or NIL."
  (if (packagep designator)
      designator
      (values (gethash (string designator) *package-registry*))))

(defun %package (designator)
  (or (find-package designator) (error 'package-error :package designator)))

(defun list-all-packages ()
  (let ((packages nil))
    (maphash (lambda (name package) (pushnew package packages)) *package-registry*)
    packages))

(defun make-package (name &key nicknames use)
  "Makes the package NAME, with NICKNAMES, using the packages USE."
  (let ((name (string name))
        (nicknames (mapcar #'string nicknames)))
    (dolist (n (cons name nicknames))
      (when (gethash n *package-registry*) (error 'package-error :package n)))
    (let ((package (%make-package-object name nicknames)))
      (dolist (n (cons name nicknames)) (setf (gethash n *package-registry*) package))
      (use-package use package)
      package)))

(defun symbol-package (symbol) (%object-ref (%check-symbol symbol) 4))
(defun keywordp (object) (and (symbolp object) (eq (symbol-package object) *keyword-package*)))

;;; Returns the symbol named NAME accessible in PACKAGE, and its status.
(defun find-symbol (name &optional (package *package*))
  "The symbol named NAME accessible in PACKAGE, and whether it is :INTERNAL,
:EXTERNAL or :INHERITED; NIL and NIL when there is none."
  (let ((package (%package package)))
    (multiple-value-bind (symbol found) (gethash name (%package-externals package))
      (if found
          (values symbol :external)
          (multiple-value-bind (symbol found) (gethash name (%package-internals package))
            (if found
                (values symbol :internal)
                (dolist (used (package-use-list package) (values nil nil))
                  (multiple-value-bind (symbol found) (gethash name (%package-externals used))
                    (when found (return (values symbol :inherited)))))))))))

(defun make-symbol (name)
  "A new uninterned symbol named NAME, whose name is a simple string."
  (unless (stringp name) (error 'type-error :datum name :expected-type 'string))
  (let ((symbol (%allocate-object 15 5 5)))
    ;; The name is a simple string of characters, whose characters the
    ;; lookup of symbols reads directly.
    (%object-set symbol 0 (if (%character-string-p name) name (%character-string name)))
    (%object-set symbol 1 (%unbound))
    symbol))

(defun %add-symbol (symbol package external)
  (setf (gethash (symbol-name symbol)
                 (if external (%package-externals package) (%package-internals package)))
        symbol)
  (unless (symbol-package symbol) (%object-set symbol 4 package))
  symbol)

;;; INTERN of the seed is in use until the reader of Core takes over, when
;;; this replaces it.
(defun %intern-in-package (name &optional (package *package*))
  "The symbol named NAME in PACKAGE, made when there is none, and its status:
NIL when it was made."
  (let ((package (%package package)))
    (multiple-value-bind (symbol status) (find-symbol name package)
      (if status
          (values symbol status)
          (let ((symbol (make-symbol name)))
            (%object-set symbol 4 package)
            (if (eq package *keyword-package*)
                (progn (%add-symbol symbol package t) (%object-set symbol 1 symbol))
                (%add-symbol symbol package nil))
            (values symbol nil))))))

(defun %symbols (designators) (if (listp designators) designators (list designators)))

(defun export (symbols &optional (package *package*))
  (let ((package (%package package)))
    (dolist (symbol (%symbols symbols) t)
      (remhash (symbol-name symbol) (%package-internals package))
      (setf (gethash (symbol-name symbol) (%package-externals package)) symbol))))

(defun import (symbols &optional (package *package*))
  (let ((package (%package package)))
    (dolist (symbol (%symbols symbols) t)
      (unless (eq (find-symbol (symbol-name symbol) package) symbol)
        (%add-symbol symbol package nil)))))

(defun shadow (names &optional (package *package*))
  (let ((package (%package package)))
    (dolist (name (%symbols names) t)
      (let ((name (string name)))
        (multiple-value-bind (symbol status) (find-symbol name package)
          (unless (member status '(:internal :external))
            (setq symbol (make-symbol name))
            (%object-set symbol 4 package)
            (%add-symbol symbol package nil))
          (pushnew symbol (%structure-ref package 6)))))))

(defun use-package (packages &optional (package *package*))
  (let ((package (%package package)))
    (dolist (used (%symbols packages) t)
      (let ((used (%package used)))
        (pushnew used (%structure-ref package 4))
        (pushnew package (%structure-ref used 5))))))

(defun %do-symbols-function (function package external-only)
  (let ((package (%package package)))
    (maphash (lambda (name symbol) (funcall function symbol)) (%package-externals package))
    ;; EXTERNAL-ONLY is T for the external symbols, :PRESENT for the symbols
    ;; present in PACKAGE, and NIL for every accessible symbol.
    (unless (eq external-only t)
      (maphash (lambda (name symbol) (funcall function symbol)) (%package-internals package)))
    (unless external-only
      (dolist (used (package-use-list package))
        ;; An inherited symbol is not accessible when a symbol of its name is
        ;; present in PACKAGE and shadows it.
        (maphash (lambda (name symbol) (when (eq (find-symbol name package) symbol) (funcall function symbol)))
                 (%package-externals used))))))

;;; The body of DO-SYMBOLS, DO-EXTERNAL-SYMBOLS and DO-ALL-SYMBOLS is an implicit
;;; tagbody after its declarations, which also cover RESULT, evaluated with
;;; VARIABLE bound to NIL (CLHS, DO-SYMBOLS).
(defun %do-symbols-expansion (variable packages kind result body)
  "The expansion of the iteration over the symbols of the PACKAGES form."
  (let* ((parts (%parse-body body nil))
         (declarations (first parts))
         (package (gensym "PACKAGE")))
    ;; MAPC, not DOLIST, so that RETURN in BODY leaves this block, not that of
    ;; DOLIST.
    `(block nil
       (mapc (lambda (,package)
               (%do-symbols-function (lambda (,variable) ,@declarations (tagbody ,@(third parts))) ,package ,kind))
             ,packages)
       (let ((,variable nil))
         ,@declarations
         ,result))))
(defmacro do-symbols ((variable &optional (package '*package*) result) &body body)
  "Evaluates BODY with VARIABLE bound to each symbol accessible in PACKAGE."
  (%do-symbols-expansion variable `(list ,package) nil result body))
(defmacro do-external-symbols ((variable &optional (package '*package*) result) &body body)
  "Evaluates BODY with VARIABLE bound to each external symbol of PACKAGE."
  (%do-symbols-expansion variable `(list ,package) t result body))

;;; Removing and renaming

(defun unuse-package (packages &optional (package *package*))
  "Removes PACKAGES from the use list of PACKAGE."
  (let ((package (%package package)))
    (dolist (used (%symbols packages) t)
      (let ((used (%package used)))
        (%structure-set package 4 (remove used (%structure-ref package 4)))
        (%structure-set used 5 (remove package (%structure-ref used 5)))))))

(defun %remove-present-symbol (symbol package)
  "Removes SYMBOL from the symbols present in PACKAGE; true when it was present."
  (let* ((name (symbol-name symbol))
         (present (or (and (eq (gethash name (%package-internals package)) symbol)
                           (remhash name (%package-internals package)))
                      (and (eq (gethash name (%package-externals package)) symbol)
                           (remhash name (%package-externals package))))))
    (%structure-set package 6 (remove symbol (%structure-ref package 6)))
    (when (and present (eq (symbol-package symbol) package)) (%object-set symbol 4 nil))
    (and present t)))

(defun unintern (symbol &optional (package *package*))
  "Removes SYMBOL from the symbols present in PACKAGE; true when it was there."
  (%remove-present-symbol (%check-symbol symbol) (%package package)))

(defun unexport (symbols &optional (package *package*))
  "Makes SYMBOLS, external in PACKAGE, internal."
  (let ((package (%package package)))
    (dolist (symbol (%symbols symbols) t)
      (multiple-value-bind (found status) (find-symbol (symbol-name symbol) package)
        (unless (and status (eq found symbol))
          (error 'package-error :package package))
        (when (eq status :external)
          (remhash (symbol-name symbol) (%package-externals package))
          (setf (gethash (symbol-name symbol) (%package-internals package)) symbol))))))

(defun shadowing-import (symbols &optional (package *package*))
  "Makes SYMBOLS present in PACKAGE, in place of any symbols of the same names,
and shadowing symbols of PACKAGE."
  (let ((package (%package package)))
    (dolist (symbol (%symbols symbols) t)
      (multiple-value-bind (found status) (find-symbol (symbol-name symbol) package)
        (when (and (member status '(:internal :external)) (not (eq found symbol)))
          (%remove-present-symbol found package)))
      (unless (eq (find-symbol (symbol-name symbol) package) symbol)
        (%add-symbol symbol package nil))
      (pushnew symbol (%structure-ref package 6)))))

(defun delete-package (package)
  "Deletes PACKAGE: its names are removed, it is no longer used by other
packages, and the symbols whose home it was have no home package. Returns T,
or NIL when PACKAGE is a package already deleted (CLHS, DELETE-PACKAGE)."
  (let ((object (if (packagep package) package (find-package package))))
    (cond ((null object)
           (cerror "Return NIL." 'package-error :package package)
           nil)
          ((null (package-name object)) nil)
          (t
           (when (package-used-by-list object)
             (cerror "Remove the package from the use lists of the packages that use it."
                     'package-error :package object)
             (dolist (user (package-used-by-list object)) (unuse-package object user)))
           (unuse-package (package-use-list object) object)
           (dolist (table (list (%package-internals object) (%package-externals object)))
             (maphash (lambda (name symbol)
                        (when (eq (symbol-package symbol) object) (%object-set symbol 4 nil)))
                      table)
             (clrhash table))
           (dolist (name (cons (package-name object) (package-nicknames object)))
             (remhash name *package-registry*))
           (%structure-set object 0 nil)
           (%structure-set object 1 nil)
           (%structure-set object 6 nil)
           t))))

(defun rename-package (package new-name &optional new-nicknames)
  "Gives PACKAGE the name NEW-NAME and the nicknames NEW-NICKNAMES."
  (let* ((package (%package package))
         (new-name (if (packagep new-name) (package-name new-name) (string new-name)))
         (new-nicknames (mapcar #'string new-nicknames)))
    (dolist (name (cons new-name new-nicknames))
      (let ((other (gethash name *package-registry*)))
        (when (and other (not (eq other package)))
          (error 'package-error :package package))))
    (dolist (name (cons (package-name package) (package-nicknames package)))
      (remhash name *package-registry*))
    (%structure-set package 0 new-name)
    (%structure-set package 1 new-nicknames)
    (dolist (name (cons new-name new-nicknames)) (setf (gethash name *package-registry*) package))
    package))

;;; Iteration over every package

(defun find-all-symbols (name)
  "The symbols named NAME present in any package."
  (let ((name (string name)) (result nil))
    (dolist (package (list-all-packages) result)
      (dolist (table (list (%package-internals package) (%package-externals package)))
        (multiple-value-bind (symbol found) (gethash name table)
          (when found (pushnew symbol result)))))))

(defmacro do-all-symbols ((variable &optional result) &body body)
  "Evaluates BODY with VARIABLE bound to each symbol present in each package."
  (%do-symbols-expansion variable '(list-all-packages) :present result body))

;;; The entries of the iteration of WITH-PACKAGE-ITERATOR over PACKAGES of the
;;; SYMBOL-TYPES, :INTERNAL, :EXTERNAL and :INHERITED: lists of a symbol, its
;;; accessibility and the package.
(defun %package-iterator-entries (packages symbol-types)
  (let ((entries nil))
    (dolist (package (if (listp packages) packages (list packages)) (nreverse entries))
      (let ((package (%package package)))
        (when (member :external symbol-types)
          (maphash (lambda (name symbol) (push (list symbol :external package) entries))
                   (%package-externals package)))
        (when (member :internal symbol-types)
          (maphash (lambda (name symbol) (push (list symbol :internal package) entries))
                   (%package-internals package)))
        (when (member :inherited symbol-types)
          (dolist (used (package-use-list package))
            (maphash (lambda (name symbol)
                       (when (eq (nth-value 1 (find-symbol name package)) :inherited)
                         (push (list symbol :inherited package) entries)))
                     (%package-externals used))))))))

(defun %package-iterator-step-form (variable)
  "The form of a step of a package iterator whose entries are in VARIABLE."
  (list 'if variable
        (list 'let (list (list '%entry (list 'pop variable)))
              '(values t (first %entry) (second %entry) (third %entry)))
        nil))

(defmacro with-package-iterator ((name package-list &rest symbol-types) &body body)
  "Evaluates BODY with NAME a local macro that returns, at each call, whether a
symbol remains, the symbol, its accessibility and its package."
  (unless symbol-types (error 'program-error))
  (let ((variable (gensym "ENTRIES")))
    `(let ((,variable (%package-iterator-entries ,package-list ',symbol-types)))
       (macrolet ((,name () (%package-iterator-step-form ',variable)))
         ,@body))))

(defmacro in-package (name)
  "Makes the package NAME current, at compile time too."
  `(eval-when (:compile-toplevel :load-toplevel :execute) (setq *package* (%package ',(string name)))))

(defun %package-definition-problem (options)
  "A list of a message and an object for the first of what CLHS, DEFPACKAGE
forbids in OPTIONS, or NIL: an unknown option, :SIZE or :DOCUMENTATION given
twice, a name in more than one of :SHADOW, :SHADOWING-IMPORT-FROM,
:IMPORT-FROM and :INTERN, and a name in both :INTERN and :EXPORT."
  (let ((seen nil) (placed nil) (interned nil) (exported nil))
    (dolist (option options)
      (let ((key (and (consp option) (car option))))
        (unless (member key '(:nicknames :use :export :shadow :intern :import-from :shadowing-import-from
                              :documentation :size))
          (return-from %package-definition-problem (list "DEFPACKAGE: unknown option:" option)))
        (when (and (member key '(:size :documentation)) (member key seen))
          (return-from %package-definition-problem (list "DEFPACKAGE: the option is given twice:" key)))
        (push key seen)
        (let ((names (case key
                       ((:import-from :shadowing-import-from) (mapcar #'string (cddr option)))
                       ((:shadow :intern :export) (mapcar #'string (cdr option)))
                       (t nil))))
          (when (member key '(:shadow :shadowing-import-from :import-from :intern))
            (dolist (name names)
              (when (member name placed :test #'string=)
                (return-from %package-definition-problem
                  (list "DEFPACKAGE: the name is in more than one option:" name)))
              (push name placed)))
          (case key
            ((:intern) (setq interned (append names interned)))
            ((:export) (setq exported (append names exported)))))))
    (dolist (name interned)
      (when (member name exported :test #'string=)
        (return-from %package-definition-problem (list "DEFPACKAGE: the name is both interned and exported:" name))))
    nil))

(defun %symbols-to-import (names package-name)
  "The symbols of NAMES accessible in the package PACKAGE-NAME. A name of no
such symbol signals a correctable PACKAGE-ERROR; continuing leaves it out
(CLHS, DEFPACKAGE)."
  (let ((symbols nil))
    (dolist (name names (nreverse symbols))
      (multiple-value-bind (symbol status) (find-symbol name package-name)
        (if status
            (push symbol symbols)
            (cerror "Leave the symbol out." 'package-error :package package-name))))))

(defmacro defpackage (name &rest options)
  "Defines the package NAME, or adds to it, with the options :NICKNAMES, :USE,
:EXPORT, :SHADOW, :SHADOWING-IMPORT-FROM, :IMPORT-FROM, :INTERN, :SIZE and
:DOCUMENTATION, applied in the order of CLHS, DEFPACKAGE: :SHADOW and
:SHADOWING-IMPORT-FROM, then :USE, then :IMPORT-FROM and :INTERN, then :EXPORT."
  (let ((problem (%package-definition-problem options)))
    (when problem
      (return-from defpackage `(%program-error ,(first problem) ',(second problem)))))
  (let ((name (string name)) (nicknames nil) (use nil) (shadows nil) (imports nil) (exports nil))
    (dolist (option options)
      (let ((names (if (member (car option) '(:documentation :size)) nil (mapcar #'string (cdr option)))))
        (case (car option)
          ((:nicknames) (setq nicknames (append nicknames names)))
          ((:use) (setq use (append use names)))
          ((:export) (push `(export (mapcar (lambda (n) (intern n ,name)) ',names) ,name) exports))
          ((:shadow) (push `(shadow ',names ,name) shadows))
          ((:intern) (push `(mapc (lambda (n) (intern n ,name)) ',names) imports))
          ((:import-from)
           (push `(import (%symbols-to-import ',(cdr names) ,(car names)) ,name) imports))
          ((:shadowing-import-from)
           (push `(shadowing-import (%symbols-to-import ',(cdr names) ,(car names)) ,name) shadows)))))
    `(eval-when (:compile-toplevel :load-toplevel :execute)
       (unless (find-package ,name) (make-package ,name :nicknames ',nicknames))
       ,@(nreverse shadows)
       (use-package ',use ,name)
       ,@(nreverse imports)
       ,@(nreverse exports)
       (find-package ,name))))
;; The documentation of a package is that of the package object, which a
;; package of the same name made later does not share.
(let ((expander (get 'defpackage '%macro-function)))
  (%define-macro 'defpackage
                 (lambda (form environment)
                   (let ((string (%option-documentation (cddr form))) (name (string (second form))))
                     (if (stringp string)
                         `(progn ,(funcall expander form environment)
                                 (eval-when (:compile-toplevel :load-toplevel :execute)
                                   (%record-documentation (find-package ,name) t ,string)
                                   (find-package ,name)))
                         (funcall expander form environment))))))


;;; Initialization: the packages of the symbols of the seed.

;;; The name of a keyword of the seed without its colon.
(defun %seed-keyword-name (name) (subseq name 1))
(defun %seed-keyword-p (name) (and (> (length name) 1) (char= (char name 0) #\:)))

(defun %initialize-packages ()
  "Makes the standard packages, gives each symbol of the seed its home package,
and makes keywords of the symbols of the seed whose names begin with a colon."
  ;; NIL and T are static symbols, made by the kernel without names.
  (%object-set nil 0 "NIL")
  (%object-set t 0 "T")
  (let ((common-lisp (make-package "COMMON-LISP" :nicknames '("CL")))
        (keyword (make-package "KEYWORD"))
        (standard (make-hash-table :test 'equal)))
    (setq *keyword-package* keyword)
    (let ((system (make-package "EIGENLISP-SYSTEM" :nicknames '("EIGL-SYSTEM")
                                                   :use (list common-lisp))))
      (dolist (name *common-lisp-names*) (setf (gethash name standard) t))
      ;; The table of the seed may hold symbols named NIL and T besides the
      ;; static symbols; those are left out.
      (dolist (symbol (append (list nil t) (%symbol-table)))
        (let ((name (symbol-name symbol)))
          (cond ((and (not (eq symbol nil)) (not (eq symbol t))
                      (or (string= name "NIL") (string= name "T"))))
                ((%seed-keyword-p name)
                 (%object-set symbol 0 (%seed-keyword-name name))
                 (%object-set symbol 4 keyword)
                 (%add-symbol symbol keyword t)
                 (%object-set symbol 1 symbol))
                ((gethash name standard)
                 (%object-set symbol 4 common-lisp)
                 (%add-symbol symbol common-lisp t))
                (t (%object-set symbol 4 system)
                   (%add-symbol symbol system nil)))))
      ;; The standard symbols that the seed has not read.
      (dolist (name *common-lisp-names*)
        (unless (nth-value 1 (find-symbol name common-lisp))
          (let ((symbol (make-symbol name)))
            (%object-set symbol 4 common-lisp)
            (%add-symbol symbol common-lisp t))))
      (make-package "EIGENLISP" :nicknames '("EIGL") :use (list common-lisp))
      (make-package "COMMON-LISP-USER" :nicknames '("CL-USER")
                                       :use (list common-lisp (find-package "EIGENLISP")))
      (setq *package* system)
      t)))
