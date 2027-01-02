# EigenLisp Core

This repository contains the source code of EigenLisp Core, the implementation of ANSI Common Lisp built on the [EigenLisp VLM](https://github.com/EigenLisp/virtual-lisp-machine). The design, specification and plan of EigenLisp are kept in [EigenLisp/design-specification](https://github.com/EigenLisp/design-specification).

## Status

Core implements the language of the ANSI Common Lisp standard, chapter by chapter, toward full conformance to the standard and to the community test suite ansi-test (plan, [decision 2.9](https://github.com/EigenLisp/design-specification/blob/main/plan/02-decisions.md)). In the [latest recorded run of ansi-test](https://github.com/EigenLisp/design-specification/blob/main/results/ansi-test/run-2026-12-30-23/README.md), it passed 21940 of 21945 tests, and the other 5 failed as expected (`test/ansi-test/expected-failures.sexp`). Its version is recorded in [CHANGELOG.md](CHANGELOG.md), one for each merged pull request, and returned by `lisp-implementation-version`.

Core is booted from source by the seed of the VLM, without a host Lisp: the seed loads the bootstrap layer and the compiler, the compiler compiles itself and then the rest of Core, and the result is saved as an image. Its functions are given native code on the hosts that permit it (decision 2.22), x86-64 Linux and x86-64 Windows, and run bytecode elsewhere. An optimizing compiler, through an intermediate representation in SSA form, is built by the plan of [compiler optimizations](https://github.com/EigenLisp/design-specification/blob/main/plan/phases/3-compiler-optimizations.md), whose first step, generating bytecode, is complete; it compiles Core and user code by default, and the variable `eigl:*optimizing-compiler*`, set to false, selects the compiler of the boot instead.

## Source

| Files | Contents |
|---|---|
| `src/00-bootstrap.lisp`, `src/01-compiler.lisp` | The bootstrap layer and the compiler to VLM bytecode, in the language of the seed |
| `src/02-macros.lisp` to `src/30-pathnames.lisp` | The rest of the language, in Common Lisp |
| `src/31-native.lisp` | Native code, translated from bytecode by the templates of the VLM |
| `src/32-ssa.lisp` to `src/35-ssa-bytecode.lisp` | The optimizing compiler: the SSA form, the translation into it, its optimizations, and the generation of bytecode from it |
| `src/36-system-interface.lisp` | The system interface of the package `EIGENLISP`, which UIOP calls: the environment, files and directories, processes and the standard streams |
| `src/37-native-lowering.lisp` | The native back end of the optimizing compiler, its first stages: the SSA form lowered to machine operations, taken out of SSA and allocated |
| `src/99-image.lisp`, `src/boot.lisp` | The saving of the image, and the driver of the boot |
| `contrib/asdf/asdf.lisp` | ASDF 3.3.7 with UIOP, built from the fork [EigenLisp/asdf](https://github.com/EigenLisp/asdf), commit `b4aaaf42` of its branch `eigenlisp-port`; distributed under its own MIT-style license, in its header |

## Building and Testing

The build requires SBCL, the repositories [metamachine](https://github.com/EigenLisp/metamachine) and [virtual-lisp-machine](https://github.com/EigenLisp/virtual-lisp-machine) beside this one, or in the directories named by `EIGL_METAMACHINE` and `EIGL_VLM`, and the GNU assembler and linker. From the root of this repository:

```sh
sbcl --script test/run.lisp
```

builds the kernel into `build/`, boots Core and saves `build/core.image`, and runs the tests: those of the compiler, its self-compilation, the boot, the tests of Core, a session of the REPL, the banner, the self-compilation of the optimizing compiler, and the documentation of the standard symbols; on Linux, it then compiles ASDF into `build/contrib/asdf.efasl` and loads it by `require`. Its exit status is 0 when every test passes. Environment variables change the build:

| Variable | Effect |
|---|---|
| `EIGL_VLM_OS=windows` | Builds the kernel for Windows, with the MinGW-w64 binutils, and runs it under Wine, or the command in `EIGL_WINE` |
| `EIGL_CODE=bytecode` | Builds Core with bytecode only, as on hosts without native code |
| `EIGL_COMPILER=current` | Keeps the compiler of the boot, for comparison with the optimizing compiler |
| `EIGL_NATIVE_INPUTS=directory` | Also writes there the kernel and the inputs that boot and test Core on its host |

## Running

```sh
build/eigenlisp build/core.image
```

starts the REPL, with a banner; `--nologo` omits its art, and `--noinform` all of it. `(require "asdf")` loads ASDF from the directory `contrib/` beside the image, or in the directory named by `EIGENLISP_HOME`; the functions in `eigl:*module-provider-functions*` decide where `require` finds a module, and ASDF adds one that loads its systems.

## ansi-test and Benchmarks

`test/ansi-test/run.lisp` runs ansi-test on the image, chapter by chapter, with a time limit for each test, and counts apart the failures that `test/ansi-test/expected-failures.sexp` lists, each with its reason; the workflow `ansi-test` runs it on GitHub Actions on a pull request labelled `ansi-test`, and posts the results there. `bench/workloads.lisp` measures the speed of Core on workloads of the language, and `bench/kernels.lisp` on the numerical kernels by which the performance goal is judged, each of which checks its result; the kernels are portable Common Lisp, and run on other implementations too. The results, with those of SBCL for the kernels, are recorded in [results/benchmarks](https://github.com/EigenLisp/design-specification/blob/main/results/benchmarks/README.md).

## About

EigenLisp Core was written by Claude (Anthropic), under the direction of the maintainer, "the Phoeron" Colin J.E. Lupton.

## License

The contents of this repository are distributed under the MIT License. See [LICENSE](LICENSE).
