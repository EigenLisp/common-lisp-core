;;; EigenLisp Core expected failures of ansi-test, in the format of the files of
;;; ansi-test's directory expected-failures/: one test name to a line, as an
;;; unqualified symbol. The authoritative list, with the reason for each test,
;;; is that of design-specification, results/ansi-test/expected-failures.md
;;; (plan, decision 2.9, item 2); this file names the same tests, for the
;;; runner, test/ansi-test/run.lisp, which counts their failures apart and
;;; reports a listed test that passes. It does not disable notes: a keyword
;;; here is an error.
;;;
;;; Copyright (c) 2026 The EigenLisp Contributors. MIT License.

;;; Note :LOOP-ITERATION-VALUES-IN-FINALLY; plan, decision 2.25.
LOOP.1.40
LOOP.1.41
LOOP.1.42
LOOP.1.43

;;; Plan, decision 2.18, item 3.
PRINT-UNREADABLE-OBJECT.2
