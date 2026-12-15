# A packed Forth interpreter in Wasm Core

The [Core module](../../../../examples/wasm-demos/forth-vm/forth.wasm) exports
`eval(code: i32, input: i32) → i64`. Instantiate it once and pass a different
program on each call. For example, `eval(0x61, 9)` squares 9 and returns 81.
The [Wasm text](../../../../examples/wasm-demos/forth-vm/forth.wat) contains
the entire interpreter. It has no imports, memory, globals or start function.

[Forth project](../../../../docs/projects/forth/README.md) ·
[Abstract Forth machine](../../../Calculi/Forth/Defs.lean) ·
[Wasm Core step rules](../Core/Step.lean) ·
[Public theorems](Thms.lean) · [Examples](Examples.lean)

## Call the module

Run from the repository root with Node.

```sh
node --input-type=module <<'JS'
import { readFileSync } from "node:fs"
const bytes = readFileSync("examples/wasm-demos/forth-vm/forth.wasm")
const { instance } = await WebAssembly.instantiate(bytes)
const run = instance.exports.eval
console.log(run(0x61, 9), run(0x5b, 9), run(0x53b, 9), run(0x11, 9))
JS
```

The results are `81n 6n 4294967290n -3n`. The middle two programs compute
`9 3 -` and `9 3 swap -`. The last program duplicates twice and needs a
third cell.

## Instruction and result format

The initial stack contains just `input`. The worker reads up to eight
hexadecimal digits of `code`, **least significant first**. All 32 input bits
and all 32 code bits are usable. A zero *remaining code* ends the program.
A zero digit with more code above it skips one slot. For example,
`0xf0000002` drops the input, skips six slots and pushes 7.

The table shows the affected stack prefix **top first**. A deeper cell, if
present, stays in place. Arithmetic wraps modulo 2³².

| Digit | Word | Before | After |
| --- | --- | --- | --- |
| `0` | skip | any | unchanged |
| `1` | dup | `x` | `x, x` |
| `2` | drop | `x` | empty prefix |
| `3` | swap | `y, x` | `x, y` |
| `4` | + | `y, x` | `x + y` |
| `5` | − | `y, x` | `x − y` |
| `6` | * | `y, x` | `x * y` |
| `7` | reserved | any | unknown word |
| `8`–`f` | literal | empty prefix | digit − 8 |

Read the result as a **signed i64**. Each refusal is an ordinary returned
value. Execution stops at the first fault or capacity violation.

| Result | Meaning |
| --- | --- |
| 0 through 2³² − 1 | Sole final cell, zero-extended |
| −1 | Reached digit 7 |
| −2 | Too few operands |
| −3 | The next stack would exceed two cells |
| −4 | End of program with zero or two cells |

For instance, `0x2211` (`dup dup drop drop`) would restore the input on
an unbounded stack. The worker returns −3 at the second `dup`. This dialect
has no named words, branches, source parser or external effects. The module
accepts the packed i32 itself. It cannot detect prior truncation by a caller
that packed more than eight digits.

## What Lean proves

All names below are in `Silmaril.Wasm.Execution.ForthVM`.

* [Bytes](Bytes.lean), [module and specification](Defs.lean),
  [instance](Instance.lean). `decode_eq` and `encodes` relate the byte array
  to the actual instruction bodies. `validate_eq` and `valid` give executable
  and declarative Core validation. `instantiate`, `ready`, `export_eq`,
  `store_ok` and `invoke_typed` establish allocation in the empty store,
  readiness, lookup of `eval` at address 0, and typing.
* `invoke_steps` gives a finite Core reduction for **every** program and
  input, at every numeric profile and host relation. The store is unchanged.
  `invoke_safe` rules out a typing violation on every host-free path.
* For a deterministic profile with any grow oracle and no host transitions,
  `invoke_finishes_iff` identifies the entire final configuration and result,
  `invoke_not_diverges` rules out infinite paths and `export_may_iff`
  characterizes observations at the named export under the Core typing
  policy. `runInvoke_complete` proves the repo's executable Core interpreter
  reaches this answer with sufficient fuel. The fuel bound is existential.
* `invoke_value_iff` relates a returned cell directly to
  [`Calculi.Forth.Eval`](../../../Calculi/Forth/Defs.lean) on the unpacked
  words. `Fits` checks every reached stack. `bounded_some_iff` preserves
  the entire abstract outcome for any finite code over this alphabet.
  `invoke_answer_iff` composes with `spec_unknown_iff`,
  `spec_underflow_iff`, `spec_overflow_iff` and `spec_depth_iff` to
  characterize each refusal. Overflow means the unbounded machine actually
  reaches depth greater than two. Its generic `invalidOperand` fault is
  unreachable here.

## Reuse the worker

`entryBody idx` calls a worker at function index `idx`. Each invocation
uses four i32 locals in `args c st` order (remaining code, top, second,
depth). Unused cells are zero. A continuing worker shifts the code right
by four unsigned bits and calls itself with updated arguments.

`dispatchCode idx ext` inserts the expression `ext` at digit 7. In this
module `idx` is 1 and `ext` returns −1. `action_word c st tail hc` relates
every nonterminal leaf to **one** original machine step, with arbitrary
remaining Forth code `tail` and `hc : c ≠ 0`. `action_external_iff`
isolates digit 7. `remaining_lt` gives the recursive bound.

`dispatch_steps` lifts a Core reduction from `resume idx ext c (action c st)`
to one from the full worker body, in any frame with the right first four
locals. The continuation can return values, trap or throw, and can change
the store and frame. `entry_steps` lifts the first call. An extension must
supply its own callback behavior, module validation and linking proofs.

## Reproduce the checks

From the repository root, use the [pinned Lean toolchain](../../../../lean-toolchain),
[WABT](https://github.com/WebAssembly/wabt) 1.0.39 and Node.

```sh
make check CHECK_TARGETS='+Silmaril.Wasm.Execution.ForthVM.Thms +Silmaril.Wasm.Execution.ForthVM.Examples'
lake env leanchecker --fresh Silmaril.Wasm.Execution.ForthVM.Examples
examples/wasm-demos/forth-vm/check.sh
```

[The artifact check](../../../../examples/wasm-demos/forth-vm/check.sh)
assembles the WAT, compares the output with the checked-in file and Lean
byte array, validates the binary, and runs the [Node tests](../../../../examples/wasm-demos/forth-vm/test.mjs).
They compare every four-digit program on six inputs with a separate stack
model, both alone and after the prefix `dup * 3 -`. Native tests sample the
eight-digit space. The Lean theorems concern the repo's Core semantics and
byte array. They do not verify WABT or the native engine.

The 439-byte `forth.wasm` has SHA-256
`c4f42e1ab90e6b7c974a991f27fe8dbd20a00150a969380ece80d3786ee62f67`.
