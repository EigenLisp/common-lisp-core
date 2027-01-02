# Changelog

The versions of EigenLisp Core. The format follows [Keep a Changelog 1.1.0](https://keepachangelog.com/en/1.1.0/), and the versions follow [Semantic Versioning 2.0.0](https://semver.org/spec/v2.0.0.html), by the rule of the [plan](https://github.com/EigenLisp/design-specification/blob/main/plan/02-decisions.md), decision 2.4, item 7: each merged pull request that changes Core gives it a new version. The interface of Core is the ANSI Common Lisp standard: behavior of the standard that Core lacked is added, and behavior that it had wrong is fixed. The versions up to 0.15.1 were assigned on 2026-12-29 by that rule; until 0.16.0, `lisp-implementation-version` stated `0.1.0 (proof of concept)`.

## [0.23.0] - 2027-01-02

[#41](https://github.com/EigenLisp/common-lisp-core/pull/41)

### Added

- The first stages of the native back end of the optimizing compiler (design-specification, native back end draft 0, sections 3 and 4), in `src/37-native-lowering.lisp`. `%native-lower` lowers a function of the SSA form to machine operations over virtual registers, takes it out of SSA, and gives the virtual registers registers and slots by the simple allocation. It returns the function as machine operations over locations, or `nil` and the reason when the function uses what this step does not translate, so that it falls back to templates (section 7). Nothing uses it yet: selection, encoding, maps and installation are the next step.
  - An SSA instruction is lowered from the instructions of the VLM that the bytecode back end emits for it (section 3.2, item 8). Core simulates the bytecode's stack over operands and puts in place of each instruction the lowering of its action, with fresh virtual registers and labels. Constants are lowered from the actions that push them, and so is the test of `branch` against `nil`.
  - Translated in this step: the inline primitives, constants that are fixnums, `nil` or `t`, required parameters, `check-arguments`, branches, jumps, phi-functions, and the return of one value, a values token of exactly one value included. Calls, closures, special variables, multiple values and dynamic frames are not, and neither are other constants.
  - Phi-functions become parallel copies at the ends of the predecessors, sequenced, with a temporary to break a cycle.
  - The simple allocation (section 4, item 5) gives one of the eight allocatable registers to a virtual register that lives within one unit (an SSA instruction, a terminator or the copies of an edge), or within a unit and the next of the same block with no collector point between them, when a register is free for the whole of its life. Every other virtual register has a slot of the frame of its own, never shared, which keeps its value reachable at least until its last use.
- The build writes the lowering of the actions with the VLM's `write-lowered-actions` (VLM 0.16.0), and the boot loads it with the native templates, into `*native-lowered-actions*`.
- Tests: an evaluator of the machine operations over their locations, in the tests, runs the lowering of functions of fixnum primitives, branches and loops, and checks it against the same functions compiled to bytecode. They include cycles of two and of three copies, values in slots, a trap, and the number of the arguments. With the copies made in order without a temporary, 5 checks fail; with every value given the same register, 22 fail.

### Fixed

- `%ssa-print` and `%ssa-read` accept a constant as the argument of a phi-function, which constant propagation makes; `%ssa-print` signaled that the constant was not a value.

## [0.22.1] - 2027-01-01

[#40](https://github.com/EigenLisp/common-lisp-core/pull/40)

### Fixed

- The value of a trap handler that returns, as `use-value` makes, takes the place of the result of the inline primitive that trapped, and the values computed before it are kept. Before, `(handler-bind ((type-error (lambda (c) (use-value 2d0 c)))) (list 10 20 (%double-add 'a 1d0) 30))` signaled that 10 was not a function, and `use-value` after `(%fixnum-quotient 5 0)` inside a `list` form signaled that 1 was not a stream. The VLM fixed the instructions in 0.15.0; Core's inline primitives `%fixnum-quotient`, `%fixnum-remainder`, `%double-high-bits` and `%double-low-bits` now use its new instructions `fixnum-quotient`, `fixnum-remainder`, `double-high-bits` and `double-low-bits`. Requires VLM 0.15.0.

## [0.22.0] - 2027-01-01

[#39](https://github.com/EigenLisp/common-lisp-core/pull/39)

### Added

- `(require "asdf")` loads ASDF, with UIOP, distributed with Core (plan decision 2.26, item 5). The file `contrib/asdf/asdf.lisp` is built from the fork EigenLisp/asdf, commit `b4aaaf42` of its branch `eigenlisp-port`. The build compiles it into `contrib/asdf.efasl` beside the image, on Linux; UIOP is not yet ported to Windows.
- `require` without pathnames calls the functions of `eigl:*module-provider-functions*` in order, each with the name of the module, until one loads it (CLHS, REQUIRE: the mechanism is implementation-dependent). An error is signaled when none does. By default, the modules distributed with Core are loaded from `contrib/` in the directory named by the environment variable `EIGENLISP_HOME`, or else in the directory of the image: the file of the module's name in lower case, of type `efasl`, or else `lisp`. ASDF adds its own provider, which loads its systems.
- `eigl:*image-pathname*`: the truename of the image from which Core was started, recorded as the image starts, or NIL.

## [0.21.2] - 2027-01-01

[#38](https://github.com/EigenLisp/common-lisp-core/pull/38)

### Changed

- `%install-code` passes the VLM's `install-code` a fourth operand, the map table of the native code, which is `nil` for the native code that Core makes today: the translation of its bytecode by templates needs no maps (plan decision 2.22, item 3). It requires virtual-lisp-machine 0.13.0 (#19), whose code objects have a sixth slot for the table; the two are merged together.

## [0.21.1] - 2026-12-31

[#37](https://github.com/EigenLisp/common-lisp-core/pull/37)

### Fixed

- `room` reports the size of the current space of the dynamic space, which now grows (VLM 0.11.0), and with the argument T its cap, where it reported a fixed size of 64 MiB. Core requires VLM 0.11.0, for the instruction `heap-size`.
- The trap handler reports the trap code 19 of VLM 0.11.0, an operand out of range, as an error naming the operand.

## [0.21.0] - 2026-12-31

[#36](https://github.com/EigenLisp/common-lisp-core/pull/36)

### Added

- `:unix` in `*features*` on Linux, as SBCL, Clozure CL and ECL have, for programs that test for the family of the host, such as UIOP.

### Fixed

- `eval`, `load` of source and the REPL evaluate the subforms of a top-level `eval-when` with `:execute`, and of a top-level `locally` without declarations, one after another as top-level forms, as they did those of `progn` and as `compile-file` does (CLHS 3.2.3.1), so that a macro defined by one is in effect for the next. UIOP depends on it.
- The variables of a destructuring `with` clause of `loop` are bound to their parts of its value before the forms of later `with` clauses are evaluated, as sequential binding requires (CLHS 6.1.2.2); they were NIL until the prologue. UIOP's `resolve-location` depends on it.
- A failure of the operating system on a named file or directory, in `delete-file`, `rename-file`, `open`, `ensure-directories-exist`, `eigl:delete-directory` and `(setf eigl:current-directory)`, signals an error of type `file-error`, as the standard requires of the functions on files, of a new subtype of both `file-error` and the internal `operating-system-error`. `delete-file` signaled an `operating-system-error` only, which UIOP's `delete-file-if-exists` does not handle.
- Compiled files have the type `efasl`, the type that the plan gives the EigenLisp FASL format (design-specification, `plan/08-naming-and-identifiers.md`, 8.3), not `fasl`.

## [0.20.0] - 2026-12-31

[#34](https://github.com/EigenLisp/common-lisp-core/pull/34)

### Added

- A public interface to the host system, exported from `eigl` (`36-system-interface.lisp`; design-specification, decision 2.26), for libraries ported to Core: `getenv` and `(setf getenv)`, `command-line-arguments`; `native-namestring`, `parse-native-namestring`, `file-kind`, `delete-directory`, `current-directory` and its setf; `run-program`, the structure `process`, `process-exit-code`, `process-alive-p`, `process-wait` and `process-kill`; `*stdin*`, `*stdout*` and `*stderr*`.
- The primitives `%os-poll-process` and `%os-kill-process`, for the VLM instructions `poll-process` and `kill-process` (virtual-lisp-machine #15, version 0.9.0, which Core now requires).

### Changed

- `run-program` replaces the internal function of the same name in `13-files.lisp`. Changes made by `(setf getenv)` are passed to the programs it launches, and are not kept in a saved image.

### Fixed

- A stray parenthesis in the tests, which made the REPL signal an error after the last check, unreported because the harness shows the error output only of a failing run.

## [0.19.0] - 2026-12-30

[#31](https://github.com/EigenLisp/common-lisp-core/pull/31)

### Added

- The optimizing compiler generates bytecode from the SSA form (design-specification, `specification/compiler-ir-v0.md`, section 4; `35-ssa-bytecode.lisp`): out of SSA by parallel copies; values used once kept on the operand stack, with the constants and parameters that precede them in an operand list pushed ahead of them, and the others in frame locals; required parameters read from the arguments where they are used; values tokens saved explicitly where code that can overwrite the values area runs before their use.
- The first optimization of the SSA form, the propagation of constants into their uses, between the translation and the back end (section 3.5; `34-ssa-optimize.lisp`), with a variable that turns it off.
- The variable `eigl:*optimizing-compiler*`, true by default, selects the optimizing compiler for `compile`, `compile-file` and the REPL, or, when false, the compiler of the boot. Core's own functions are compiled again by the optimizing compiler before the image is saved, and the test suite checks that the compiler's compilation of itself is a fixed point.
- Tests that compile the same forms by both compilers and compare their results: chosen forms, regression tests, and 100 seeded random forms on every run.
- The ansi-test harness counts apart the failures listed with their reasons in `test/ansi-test/expected-failures.sexp`, and reports a listed test that passes or does not exist (decision 2.9, item 2).
- A README.

### Changed

- An object without a `print-object` method of its own prints with its identity, as `#<PLAIN {12}>`.
- Bignums are divided by Algorithm D of Knuth (*The Art of Computer Programming*, vol. 2, section 4.3.1), one digit of the quotient at a time, in place of bit by bit.
- The shortest decimal of a float is found by an exact test of whether each candidate lies within half a unit in the last place of the float, in place of reading each candidate back; the results are unchanged.

### Fixed

- The expander of a local macro is defined in the local macros and symbol macros around the `macrolet`, not in the null lexical environment (CLHS, `macrolet`).
- `~E` drops the digit into which rounding carries, so that it prints no more significant digits than requested.
- The ansi-test harness makes the directory `scratch/` of the files chapter for the chapters after it, which each run in a job of its own on GitHub Actions.

## [0.18.0] - 2026-12-29

[#30](https://github.com/EigenLisp/common-lisp-core/pull/30)

### Added

- The SSA form of the optimizing compiler (design-specification, `specification/compiler-ir-v0.md`, sections 3, 5 and 6; `32-ssa.lisp`): functions with nested functions, blocks, phi-functions, instructions and terminators, among them the frames of catches, non-local blocks and tagbodies, and `unwind-protect`, with their landing blocks; a text form that prints and reads back; and a checker of its invariants, with dominators.
- The translation of the conversion's nodes into the SSA form by the algorithm of Braun et al. (`33-ssa-translate.lisp`): variables become SSA values, or cells when captured and assigned or assigned within a frame narrower than their binding; trivial phi-functions are removed.
- The conversion keeps declarations (section 2): `type`, `ignore`, `ignorable` and `dynamic-extent` on the variables they bind; `ftype`, `inline`, `notinline` and `optimize` in the environment and on function records; free type declarations, and `the`, as `:the` nodes. Each call of a global function records what may be assumed of it by the standard: standard, same file, inline or declared, or none.
- `defun` keeps the lambda expression of a function proclaimed `inline` in the null lexical environment, and `compile-file` records the functions a file defines.
- Every function of the compiler has a documentation string.

### Fixed

- A `special` declaration that follows the documentation string of a lambda body is obeyed (CLHS 3.4.11).

## [0.17.0] - 2026-12-29

[#29](https://github.com/EigenLisp/common-lisp-core/pull/29)

### Added

- Native code (decision 2.22): Core translates the bytecode of each function it compiles into native code, by the templates of the instructions that the VLM gives (`31-native.lisp`), and installs it with `%install-code`, keeping the bytecode. Native code calls native code directly (VLM draft 0, 5.4).
- Core's own functions are given native code before the image is saved, and images keep native code.
- A build with bytecode only: with the environment variable `EIGL_CODE` set to `bytecode`, Core and the code it compiles run bytecode, as on the hosts that permit no native code.
- The benchmark workloads, `bench/workloads.lisp`, measured natively and with bytecode only (design-specification, `results/benchmarks`).

## [0.16.0] - 2026-12-29

[#28](https://github.com/EigenLisp/common-lisp-core/pull/28)

### Added

- The REPL prints a banner, `(λv): EigenLisp`, in plain ASCII, with the type and version of the implementation, "Common Lisp for Scientific Computing", and its copyright and license, when it starts, unless the command line has `--noinform`; with `--nologo`, it prints the lines without the art.
- The ansi-test harness gives each test, and the loading of each file, a time limit of its own, and prints the banner of the kernel under test.
- A workflow runs ansi-test on GitHub Actions, one job for each chapter, and merges the results.

### Fixed

- `~F`, `~E` and `~$` round the exact value of a float when they write fewer digits than its shortest decimal (`FORMAT.E.26`).
- Every documented definition of Core keeps its documentation string, which `documentation` returns: the defining macros record their strings from `02-macros.lisp` on, where those defined before `24-documentation.lisp` discarded them. A test of the build checks the documentation of every symbol of `COMMON-LISP` that the sources document (375).

## [0.15.1] - 2026-12-29

[#27](https://github.com/EigenLisp/common-lisp-core/pull/27)

### Fixed

- `pprint-logical-block` makes its object current only within its block (`PPRINT-LOGICAL-BLOCK.17`).
- `map`, `concatenate` and `make-sequence` accept result types `(or ...)` whose alternatives denote sequences of one kind (decision 2.21).

## [0.15.0] - 2026-12-29

[#26](https://github.com/EigenLisp/common-lisp-core/pull/26)

### Added

- Forward-referenced classes: a class may name a superclass not yet defined.

### Fixed

- `call-next-method` checks that its arguments give the same applicable methods; the long form of `define-method-combination`, and the other failures of the twentieth ansi-test run.

## [0.14.0] - 2026-12-28

[#25](https://github.com/EigenLisp/common-lisp-core/pull/25)

### Added

- Floating-point exceptions signal their conditions, with a `use-value` restart, and `eigl:with-float-traps-masked` masks them within its body (decision 2.20).

## [0.13.1] - 2026-12-28

[#24](https://github.com/EigenLisp/common-lisp-core/pull/24)

### Fixed

- Initialization of instances (CLHS 7.1), `find-method`, pathnames, and the other failures of the eighteenth ansi-test run.

## [0.13.0] - 2026-12-28

[#23](https://github.com/EigenLisp/common-lisp-core/pull/23)

### Added

- Weak pointers, and tables of EQ keys held weakly.

### Changed

- `print-unreadable-object` writes the identity of an object as a serial number, `{N}`, for as long as it lives (decision 2.18).
- Symbols printed readably follow the case of the standard readtable, and names are escaped against `*print-base*` (decision 2.19).

## [0.12.3] - 2026-12-27

[#22](https://github.com/EigenLisp/common-lisp-core/pull/22)

### Fixed

- `~:@>`, `~{~}`, `~(...~)` with `~^`, a negative MINPAD, and the printing of `#\Space`.

## [0.12.2] - 2026-12-27

[#21](https://github.com/EigenLisp/common-lisp-core/pull/21)

### Fixed

- `gcd`, `lcm`, `psetf`, `setf` of `ldb` and `mask-field`, local setf functions, `ccase`, `multiple-value-setq` and packages.

## [0.12.1] - 2026-12-27

[#20](https://github.com/EigenLisp/common-lisp-core/pull/20)

### Fixed

- Bounding indices, `:from-end`, stream designators, broadcast streams and `ensure-generic-function`.

## [0.12.0] - 2026-12-27

[#19](https://github.com/EigenLisp/common-lisp-core/pull/19)

### Changed

- Control characters are named by their standard or semi-standard names, or by their Unicode abbreviations (decision 2.16).
- `ensure-generic-function`, `defgeneric` and `defmethod` signal an error for the name of an ordinary function of the standard (decision 2.17).

### Added

- The places of `fourth`, `fifth`, `the` and `apply`, and `&whole` at any level of a destructuring lambda list.

## [0.11.1] - 2026-12-27

[#18](https://github.com/EigenLisp/common-lisp-core/pull/18)

### Fixed

- `map-into` with a fill pointer, `~F`, `~E` and `~:T`, justification with pretty-printing directives, and the names of non-graphic characters.

## [0.11.0] - 2026-12-27

[#17](https://github.com/EigenLisp/common-lisp-core/pull/17)

### Changed

- `standard-object` is above `class` and `method` (decision 2.14), and the standard generic functions are generic functions (decision 2.15).

### Fixed

- `loop`, `dolist`, `dotimes`, `ecase`, `etypecase`, `parse-integer`, `make-sequence` and the bounds of the case functions of strings.

## [0.10.0] - 2026-12-26

[#16](https://github.com/EigenLisp/common-lisp-core/pull/16)

### Added

- Vectors of element type `nil`, which are strings (decision 2.13).

## [0.9.3] - 2026-12-26

[#15](https://github.com/EigenLisp/common-lisp-core/pull/15)

### Fixed

- String designators, implicit blocks of local functions, declarations in the bodies of the stream macros and `handler-case`, `~B`, `~O`, `~X`, `loop`, `defstruct`, and the other most frequent failures of the ninth ansi-test run.

## [0.9.2] - 2026-12-26

[#14](https://github.com/EigenLisp/common-lisp-core/pull/14)

### Fixed

- An image takes the current directory of its process as `*default-pathname-defaults*`; errors of files, and the chapter *types-and-classes*.

## [0.9.1] - 2026-12-25

[#13](https://github.com/EigenLisp/common-lisp-core/pull/13)

### Fixed

- The reader: the end of file, `end-of-file` and `reader-error` where the standard requires them, and the chapter *reader*.

## [0.9.0] - 2026-12-25

[#12](https://github.com/EigenLisp/common-lisp-core/pull/12)

### Added

- Places in their lexical environment, `(setf values)` and `(setf getf)`, and slots with `:allocation :class`.

## [0.8.0] - 2026-12-25

[#11](https://github.com/EigenLisp/common-lisp-core/pull/11)

### Added

- Redefinition of classes, with versions of their layouts, `change-class`, and the local time zone (decisions 2.11 and 2.12).

## [0.7.0] - 2026-12-25

[#10](https://github.com/EigenLisp/common-lisp-core/pull/10)

### Added

- Restarts associated with conditions, interactive restarts, `ccase` and `ctypecase`; the remaining functions of hash tables and of time, and the other operators that the fourth ansi-test run found undefined.

## [0.6.1] - 2026-12-25

[#9](https://github.com/EigenLisp/common-lisp-core/pull/9)

### Fixed

- Floats of the default format print without an exponent marker (CLHS 22.1.3.1.3).

## [0.6.0] - 2026-12-24

[#8](https://github.com/EigenLisp/common-lisp-core/pull/8)

### Added

- The pretty printer (CLHS 22.2), `*print-circle*`, and the remaining directives of `format`.

## [0.5.1] - 2026-12-24

[#7](https://github.com/EigenLisp/common-lisp-core/pull/7)

### Fixed

- Core keeps macro functions and special proclamations under internal property indicators, not under symbols of the package `COMMON-LISP`.

## [0.5.0] - 2026-12-24

[#6](https://github.com/EigenLisp/common-lisp-core/pull/6)

### Added

- Logical and byte functions on all integers, float functions and constants, `define-modify-macro`, `defsetf`, `define-setf-expander`, and broadcast, concatenated, echo and synonym streams.

### Fixed

- `program-error` for mismatches of arguments and keywords, and printing under the readtable case and `*print-case*`.

## [0.4.0] - 2026-12-23

[#5](https://github.com/EigenLisp/common-lisp-core/pull/5)

### Added

- `with-standard-io-syntax`, and the functions of conses, sequences, strings and characters with the lambda lists of the standard.

## [0.3.0] - 2026-12-23

[#4](https://github.com/EigenLisp/common-lisp-core/pull/4)

### Added

- Complex numbers, the irrational and transcendental functions, bit vectors, array headers, and what the support files of ansi-test need to load.

## [0.2.0] - 2026-12-23

[#3](https://github.com/EigenLisp/common-lisp-core/pull/3)

### Added

- The operating-system interface on the system instructions of the VLM: files, directories, time, the environment, processes and sockets, with streams, pathnames and `load`.

## [0.1.0] - 2026-12-22

[#2](https://github.com/EigenLisp/common-lisp-core/pull/2)

### Added

- The Core of the proof-of-concept pass: the bootstrap layer, the compiler to VLM bytecode, which compiles itself, and the rest of Core, compiled.

[0.22.0]: https://github.com/EigenLisp/common-lisp-core/pull/39
[0.21.2]: https://github.com/EigenLisp/common-lisp-core/pull/38
[0.21.1]: https://github.com/EigenLisp/common-lisp-core/pull/37
[0.21.0]: https://github.com/EigenLisp/common-lisp-core/pull/36
[0.20.0]: https://github.com/EigenLisp/common-lisp-core/pull/34
[0.19.0]: https://github.com/EigenLisp/common-lisp-core/pull/31
[0.18.0]: https://github.com/EigenLisp/common-lisp-core/pull/30
[0.17.0]: https://github.com/EigenLisp/common-lisp-core/pull/29
[0.16.0]: https://github.com/EigenLisp/common-lisp-core/pull/28
[0.15.1]: https://github.com/EigenLisp/common-lisp-core/pull/27
[0.15.0]: https://github.com/EigenLisp/common-lisp-core/pull/26
[0.14.0]: https://github.com/EigenLisp/common-lisp-core/pull/25
[0.13.1]: https://github.com/EigenLisp/common-lisp-core/pull/24
[0.13.0]: https://github.com/EigenLisp/common-lisp-core/pull/23
[0.12.3]: https://github.com/EigenLisp/common-lisp-core/pull/22
[0.12.2]: https://github.com/EigenLisp/common-lisp-core/pull/21
[0.12.1]: https://github.com/EigenLisp/common-lisp-core/pull/20
[0.12.0]: https://github.com/EigenLisp/common-lisp-core/pull/19
[0.11.1]: https://github.com/EigenLisp/common-lisp-core/pull/18
[0.11.0]: https://github.com/EigenLisp/common-lisp-core/pull/17
[0.10.0]: https://github.com/EigenLisp/common-lisp-core/pull/16
[0.9.3]: https://github.com/EigenLisp/common-lisp-core/pull/15
[0.9.2]: https://github.com/EigenLisp/common-lisp-core/pull/14
[0.9.1]: https://github.com/EigenLisp/common-lisp-core/pull/13
[0.9.0]: https://github.com/EigenLisp/common-lisp-core/pull/12
[0.8.0]: https://github.com/EigenLisp/common-lisp-core/pull/11
[0.7.0]: https://github.com/EigenLisp/common-lisp-core/pull/10
[0.6.1]: https://github.com/EigenLisp/common-lisp-core/pull/9
[0.6.0]: https://github.com/EigenLisp/common-lisp-core/pull/8
[0.5.1]: https://github.com/EigenLisp/common-lisp-core/pull/7
[0.5.0]: https://github.com/EigenLisp/common-lisp-core/pull/6
[0.4.0]: https://github.com/EigenLisp/common-lisp-core/pull/5
[0.3.0]: https://github.com/EigenLisp/common-lisp-core/pull/4
[0.2.0]: https://github.com/EigenLisp/common-lisp-core/pull/3
[0.1.0]: https://github.com/EigenLisp/common-lisp-core/pull/2
