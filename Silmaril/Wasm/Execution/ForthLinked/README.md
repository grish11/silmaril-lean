# Linking a packed Forth interpreter to a Wasm dictionary

The [Core interpreter](../../../../examples/wasm-demos/forth-linked/forth.wasm)
imports one function, `dict.word : i32 → i32`, and exports
`eval : (i32, i32) → i64`. Supply a Wasm instance with a `word` export.
Each reached opcode 7 calls that instance with the top cell. The word runs
in its own module, so it can access its own globals, memories and imports.

See the [Forth project](../../../../docs/projects/forth/README.md) and the
[closed interpreter](../ForthVM/README.md) for the shared language and
dispatch code. This module has no memory or start function.

## Try two dictionaries

From the repository root, run the same program with two providers.

```sh
cd examples/wasm-demos/forth-linked
node run.mjs inc.wasm    0x77 7   # 9
node run.mjs double.wasm 0x77 7   # 28
node run.mjs counter.wasm 0x77 7  # 10
```

The CLI takes a path to an import-free provider. For a provider with imports,
instantiate it with the required imports and pass the instance to
[`link(provider)`](../../../../examples/wasm-demos/forth-linked/run.mjs).
The returned function is the VM's Wasm export. Provider instances may be
shared by several VMs. An incompatible export fails at instantiation.

## Program and result

The first argument packs eight hexadecimal digits, executed low digit first.
The second seeds a stack of capacity two. Zero skips, 1 duplicates, 2 drops,
3 swaps, 4–6 add, subtract and multiply, 7 replaces the top by the imported
word's result, and 8–15 push literals 0–7. Arithmetic wraps modulo 2³².
Subtraction computes second minus top.

The first stack fault stops execution. An empty stack at 7 returns −2
without calling the provider. A trap or exception from a reached call
propagates through the worker and entry, retaining the store at the point
of failure. The interpreter never rolls back earlier calls.

| Signed i64 result | Meaning |
| --- | --- |
| 0 through 2³² − 1 | Zero-extended final cell |
| −2 | Stack underflow |
| −3 | Capacity exceeded |
| −4 | Final depth is not one |

All digits are assigned in this profile. The closed VM reserves 7 and
returns −1 when it reaches it.

## Lean interfaces and guarantees

Import `Silmaril.Wasm.Execution.ForthLinked.Thms` for the
[theorems](Thms.lean). The [module and source definitions](Defs.lean),
[bytes](Bytes.lean), [instance layout](Instance.lean) and
[execution relation](Spec.lean) can be imported independently of the proofs.

- `decode_eq`, `encodes` and `valid` connect the 480-byte binary to the
  validated Core module. `resolveWord?_iff` characterizes the executable
  resolver by named export lookup, a Wasm body and the exact closed function
  type. The lower-level `instantiate` theorem accepts Core's import typing,
  including subtyping.
- Start with the provider's ready instance and current store `s`, after
  its own segments and start have run. Given a successful resolution to
  address `a`, `link_word` proves `Core.Entry.ReadyAfter` for the interpreter
  and `Installed` in the shared store. With `b = s.funcs.length`, module
  indices 0, 1 and 2 map to addresses `a`, `b` and `b + 1`. `export_eq`
  resolves `eval` to `b`. `preserved` retains every earlier function,
  including the provider's captured module. `linked_ok` and `invoke_typed`
  give store and invocation typing from a well-formed input store.
- `instruction` steps the original Forth machine on ordinary digits.
  `action_eq` relates it to the dispatch tree. `Runs` uses a real
  `Core.invoke` in the current store for each reached, nonempty 7.
  `invoke_steps` realizes every finite source run at any profile when host
  calls preserve the existing function instances. `installed_after` allows
  a subsequent invocation in the resulting store.
- `closed_steps` gives the closed VM's result and unchanged store whenever
  its result is different from −1, even with an unreachable 7. `pure_runs`
  applies a pure model only with evidence that the real word realizes it.
  `example_invoke_steps` supplies this for both `inc` and `double` at every
  code and input, profile and host.
- `WordFinishesOn` requires one finite word execution per input in stores
  satisfying an invariant. A successful call must return one i32 and
  reestablish that invariant. A trap or throw ends the run. `exists_run`
  lifts this local condition to every program. At a deterministic profile
  without host calls, `adequate` gives both directions. Given a particular
  source run, `finishes_iff` characterizes all finite observations,
  `not_diverges` excludes infinite executions and `runInvoke_complete`
  gives sufficient fuel in a well-formed store.

A compatible signature alone cannot guarantee that an arbitrary word
terminates. There is no fixed bound on its execution time or on host effects.
The general simulation is forward for nondeterministic hosts. The stateful
counter is a runtime regression fixture. The two pure providers have
all-input Lean proofs. Component lifting is a separate development.

## Verify

From the repository root, use the [pinned Lean toolchain](../../../../lean-toolchain),
[WABT](https://github.com/WebAssembly/wabt) 1.0.39 and Node.

```sh
make check CHECK_TARGETS='+Silmaril.Wasm.Execution.ForthLinked.Thms +Silmaril.Wasm.Execution.ForthLinked.Tests'
lake env leanchecker --fresh Silmaril.Wasm.Execution.ForthLinked.Tests
examples/wasm-demos/forth-linked/check.sh
```

The [artifact check](../../../../examples/wasm-demos/forth-linked/check.sh)
reassembles and validates all four binaries, then re-elaborates the
[file-identity and failure tests](Tests.lean) to bypass Lake's cache for
included files. The [Node suite](../../../../examples/wasm-demos/forth-linked/test.mjs)
compares both dictionaries with a list-stack interpreter on every four-digit
program and 10,000 seeded eight-digit inputs. It checks agreement with the
closed VM, linking errors, shared globals, first-fault behavior and effects
retained on a trap. These tests exercise the native engine. The Lean proofs
concern the repository's Core semantics.

SHA-256 of `forth.wasm` is
`c5986c0739a95b0544bd9a75c444d8bc436c4fa35e990c6e42bbbc3b7652bbe8`.
