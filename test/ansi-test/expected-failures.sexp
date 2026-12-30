;;; EigenLisp Core expected failures of ansi-test, in the format of the files of
;;; ansi-test's directory expected-failures/: one test name to a line, as an
;;; unqualified symbol. A test is listed here when Core, by a decision of the
;;; plan, follows a reading of the standard other than the test's, or when the
;;; test rests on an assumption that the standard does not settle. The runner,
;;; test/ansi-test/run.lisp, counts these failures apart, and reports a listed
;;; test that passes. It does not disable notes: a keyword here is an error.
;;;
;;; Copyright (c) 2026 The EigenLisp Contributors. MIT License.

;;; The value of a variable of a for-as-arithmetic subclause in the epilogue of
;;; LOOP. The standard says when the iteration terminates, but not what value
;;; the variable has then (CLHS 6.1.2.1.1); these tests assume that it never
;;; passes the limit, and ansi-test marks them with the notes
;;; :LOOP-ITERATION-VALUES-IN-FINALLY and :ANSI-SPEC-PROBLEM. Core's variable
;;; holds the value that failed the test of termination, as SBCL's does
;;; (design-specification, plan, decision 2.25).
LOOP.1.40
LOOP.1.41
LOOP.1.42
LOOP.1.43

;;; The space after the type in PRINT-UNREADABLE-OBJECT when the body writes
;;; nothing. Core writes none, as in #<CONS>, as Clozure CL does, where the
;;; wording of the standard, which this test follows, has one (design-
;;; specification, plan, decision 2.18, item 3).
PRINT-UNREADABLE-OBJECT.2
