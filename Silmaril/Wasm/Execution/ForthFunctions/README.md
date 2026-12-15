# Forth with WebAssembly function exports

This interpreter takes a Core module as data. Forth owns the dictionary, data stack,
branches and return frames. The module supplies the meaning of the primitive names.
The same program can therefore run against different implementations of the same
interface. See also the [Forth guide](../../../../docs/projects/forth/README.md),
[open Forth machine](../../../Calculi/Forth/Effects/Defs.lean) and
[Core module and function entry](../Core/Entry/Defs.lean).

## Run it

Import [Defs](Defs.lean) for the interpreter. `start? oracle fuel input` takes a
decoded module, initial store and resolved import addresses. It uses
[checked startup](../../SingleThreaded/Exec/CheckedRun.lean) to validate the module,
check the imports, initialize segments and execute the start function. Only a stopped
empty return publishes a ready instance. `none` does not diagnose the cause. Use
`runChecked?` directly to inspect the initialization configuration and outcome.

`exportRules ready.instance_ test` exposes every function export as a dictionary word.
Alternatively, supply an arbitrary dictionary whose bodies use `.prim "name"`.
`run? rules oracle ready steps fuel code stack` leaves the instance fixed and threads
the current store through requests. The budgets apply to Forth transitions and to
each [Core invocation](../../SingleThreaded/Exec/InvokeRun.lean), respectively.

| Result | Meaning |
| --- | --- |
| `some (.inl (.ok st))` | Finished with the given stack and store |
| `some (.inl (.error e st))` | Fault with the given stack and store |
| `some (.inr c)` | Forth budget exhausted. Resume with `Effects.runM` on `c`. |
| `none` | No completed Wasm reply within budget, possibly an unanswered host callout |

[Examples](Examples.lean) includes a mutable global initialized by start and two
implementations of `pair : (i32, i64) → (i64, i32)`. Both use the same Forth
dictionary. These expressions can be evaluated in a Lean file.

```lean
module
meta import Silmaril.Wasm.Execution.ForthFunctions.Examples

open Silmaril.Wasm.Execution.ForthFunctions.Examples
#eval direct false
#eval probe true [.call "calculate"]
#eval probe false [.lit (.i32 8), .prim "fail"]
```

## What the proofs compare

[Spec](Spec.lean) and [Thms](Thms.lean) use the following observations.

- Successful startup from a `StoreOk` store gives module/import typing, Core
  `Entry.ReadyAfter` and a valid ready store. Startup completeness assumes successful
  validation and executable initialization and a finite successful run from that point.
- `resolve?_iff` identifies an export's actual function address and expanded runtime
  type. This is the callee's type, including for re-exports. No equality with a
  syntactically declared import supertype is assumed. Resolution survives store extension.
- `prepare_sound` and `prepare_complete` characterize admission by a split
  `args.reverse ++ tail` and Core `ValOk` in parameter order. Missing functions,
  underflow and bad argument types leave the input intact. Forth literals are
  untyped until checked. No property of an arbitrary untouched suffix is assumed.
- For admitted calls, `calls_iff` requires an actual `Entry.Finishes` from `invoke`.
  A normal return gives `results.reverse ++ tail`. Traps and throws consume the
  arguments, retain the suffix and report `.invalidOperand` with Wasm failure
  detail in the world. All three retain the final store, including prior writes.
  `invocation_typed` proves result typing and store extension for any lawful host
  and profile. `success_typed` transports even reference types on the suffix.
- `within_iff` fixes the Forth budget and characterizes exactly the possible
  terminal and suspended results for some uniform Wasm budget. `exec_iff` is
  the unbounded finite-answer version. These compare the independent Forth step
  rules and Core transitions with the bounded interpreter, assuming a valid
  current store, a fixed grow oracle and host-free execution. The two readings
  share the preflight fault classification.

A non-returning Wasm function produces no atomic Forth reply. These theorems
do not distinguish divergence inside a call from an unanswered host request,
bound execution costs, or implement a Wasm compiler or component runtime.

```sh
make check CHECK_TARGETS="+Silmaril.Wasm.Execution.ForthFunctions.Thms +Silmaril.Wasm.Execution.ForthFunctions.Examples"
```

## Stack typing and an exported word

[Typed.Defs](Typed/Defs.lean) specializes the shared
[Forth type system](../../../Calculi/Forth/Typed/Defs.lean). `Typed.system ready s`
uses the interface resolved at `ready.store` while interpreting each known cell
type with `ValOk s`. Both parameter and result shapes are reversed. Numeric and
vector literals have their Wasm type. Raw reference literals have an opaque
sort, which cannot discharge a parameter type. A reference received from Wasm
can have a known reference type. The flag sort is i32. The rules still choose
the flag test.

[Typed.Thms](Typed/Thms.lean) proves that the generated dictionary implements
its signature table. For any well-typed recursive dictionary, valid store extending
the linked store, and well-typed live stack, code and frames, `runs_safe` proves
that every run returns the prescribed shape, raises a Core trap or a valid thrown
exception, or suspends with typed frames. `run?_safe` specializes this guarantee
to the checked runner. Typing does not ensure termination or an answer to a host
callout. [The GC example](Typed/Examples.lean) allocates a box, passes its fresh
address through Forth, and reads it back. The same address fails preflight
before allocation.

[Realization.Defs](Realization/Defs.lean) adds an exported Wasm implementation
of the Forth dictionary word `calculate` to both example modules.
[Realization.Thms](Realization/Thms.lean) checks both finite typings for
every suffix shape, executes both implementations and proves a singleton
operational behavior for every stack suffix at the post-start store.
`export_finishes` gives the Core invocation itself. This is a concrete
realization at two linked stores, with no claim about arbitrary rewrites,
later stores or compilation of other words.

```sh
make check CHECK_TARGETS="+Silmaril.Wasm.Execution.ForthFunctions.Typed.Thms +Silmaril.Wasm.Execution.ForthFunctions.Typed.Examples +Silmaril.Wasm.Execution.ForthFunctions.Realization.Thms"
```

## Programs, observations and satisfaction

[Models.Defs](Models/Defs.lean) packages the oracle, ready instance, valid
store, control rules and checked dictionary signatures. `Models.exports`
constructs this package from successful startup. Empty call declarations
also admit an arbitrary untyped dictionary. Models interpret public names,
primitive indices and literal cells in the chosen package.

The input is **any stack at the linked store**, with no failure pending.
The output is the complete terminal reply, including the stack, store,
Forth fault and any Wasm failure detail. Typed equations and refinements
further restrict the input to the arrow's declared shape. These are the
existing [Forth](../../../Calculi/Forth/Institution/README.md) and
[typed Forth](../../../Calculi/Forth/TypedInstitution/README.md) institutions.

[Models.Thms](Models/Thms.lean) and
[Models.Interpretation](Models/Interpretation.lean) identify four readings.

| Reading | Source of observations |
| --- | --- |
| `operational` | Finite runs of the open Forth step rules with Core invocations |
| `computed` | Terminal results of the executable interpreter at some pair of budgets |
| `denoted` | Membership in the powerset least solution for recursive control |
| `treeReturns` | Finite return paths of the open interaction tree under the Core reply relation |

The readings are equal, hence so are satisfaction and the institution diagrams.
`asSystem_reduct` commutes with change of public alphabet. `finite_arrow_iff`
and `tree_arrow_iff` compare the existing program functors at the linked input
store with the executable observations. The functors themselves act on more
states. Equality at a single store does not imply equality of their entire
arrows or permit substitution after arbitrary mutations. Infinite executions,
timings and unanswered host calls are outside these finite observations.

[Models.Checks](Models/Checks.lean) proves that a public implementation
equation holds for both module models and a constant-result equation
distinguishes them. In the addition model a common prefix that writes 5
to the global breaks the equality with the constant result 13. The same
file refutes a typed refinement which would discard a
GC allocation because the final stack equals the initial stack.

```sh
make check CHECK_TARGETS="+Silmaril.Wasm.Execution.ForthFunctions.Models.Interpretation +Silmaril.Wasm.Execution.ForthFunctions.Models.Checks"
```

## Choosing an observation for program rewrites

[Views.Defs](Views/Defs.lean) uses
[Forth observation projections](../../../Calculi/Forth/Institution/Observed/Defs.lean)
on the same linked models. The following rows run from stronger to weaker
tests of an equation or refinement.

| View | Inputs | Terminal observations |
| --- | --- | --- |
| `full` | All stacks and worlds, including invalid stores | Full reply |
| `live` | All stacks at valid stores extending the linked store, no pending failure | Full reply |
| `startup` | All stacks at the chosen linked store, no pending failure | Full reply |
| `startupStacks` | Same starting world as `startup` | Success stack or Forth fault tag |

The first three views also retain the entire input. The last retains the input
stack. Forth's unrestricted `stackOnly` considers all initial worlds.

[Views.Thms](Views/Thms.lean) proves each downward implication.
`startup_image` reinserts the known input world into the executable observation.
The map is injective, so `startup_sat_iff` gives both directions using
[Forth's exact-image theorem](../../../Calculi/Forth/Institution/Languages/Thms.lean).
For substitutions across calls, use `live`. Its domain includes mutable writes
and allocations allowed by Core store extension, even in stores that the
current dictionary may never reach. Successful runs preserve this domain.
`live_append` composes through the exact intermediate store and propagates
errors unchanged. Equations and refinements compose, and `live_congruence`
applies to the existing [specification quotient](../../../Calculi/Forth/Institution/Specification/Defs.lean).
`live_iff_run` and `live_iff_rel` give the executable and relational
characterizations on this domain.

[Examples](Views/Examples.lean) proves that inlining the dictionary body
works across valid stores in both modules. The startup constant fails that
test. A write to the global leaves every input stack unchanged, so dropping
the final store equates it with empty code. Neither of the last two downward
implications reverses in general.

```sh
make check CHECK_TARGETS="+Silmaril.Wasm.Execution.ForthFunctions.Views.Examples"
```

## Calling the packed Forth interpreter

[Packed.Defs](Packed/Defs.lean) supplies the
[Core Forth VM](../ForthVM/README.md) as the dictionary module.
`Packed.startup` identifies the actual instance returned by checked
startup. The generated word `eval` consumes the input cell above the packed
program, both i32, and returns one i64. [Packed.Thms](Packed/Thms.lean)
proves exact finite execution for every program, input and suffix,
including the unchanged Wasm store. `value_iff` connects the nested
interpreter to the original Forth evaluation relation with the VM's
stack capacity condition.

For example, code `0x61` squares the input modulo 2³² and widens the
result. Code `0x2211` exceeds the inner two-slot capacity and returns
`-3`. All inner refusals are ordinary values for the outer interpreter.
This composition inherits the packed VM's eight-digit limit and instruction set.

```sh
make check CHECK_TARGETS="+Silmaril.Wasm.Execution.ForthFunctions.Packed.Thms"
```
