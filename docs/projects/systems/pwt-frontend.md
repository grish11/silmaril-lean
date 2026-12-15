# Concrete PwT statements

Import [Frontend.Thms][cmd] for the fixed-location Coq language with pure
expression trees. [Terms.Thms][terms] works without the pomset library.
The namespace is `Silmaril.Semantics.PwT.Frontend`.

`result_ofStmt` identifies **exactly the same models** as the existing
Lean [Coq-rule denotation][den] for every source statement, with no
well-formedness or syntactic premise. `result_wf` applies also to the
extended language. These are Lean theorems. They do not certify a
translation from Coq or equate the different semantics in the draft.

```lean
import Silmaril.Semantics.PwT.Frontend.Thms

open Silmaril.Semantics.PwT Silmaril.Semantics.PwT.Frontend

def incrementAndPublish (r : Reg) (x : Cell) : Command :=
  .seq (r :=ₚ (Term.var r).byteAdd 1 (.var r)) (.store x .release (.var r))
```

## Source inventory

[weakmemory/pwt][src], revision `db71212434a3d661a882c150458b4337ed68589e`,
has source tree `e9d0463aff5684f4d532bafc842c16fec37d70af`. The three
Git blob IDs below pin the grammar and the rules independently.

| File | Git blob ID |
|---|---|
| [Language.v][lang] | `177e532045cf6818df08a65b2e8275d2be81d5e4` |
| [Formula.v][form] | `47b9d1f5dd6a1c68d7f884e143c2fa68c63581bb` |
| [Semantics.v][sem] | `43863f881b2662263901d555a1faf01262a44a6e` |

The chosen language is all of `Expr.t` and `Stmt.t`, interpreted at a
thread ID. [Command.ofStmt][defs] gives the following map. The source
`Prog.t` is already represented by `PwT.Program`, a finite thread map.
The source judgment takes one statement and thread, with no extra rule
for running the whole map.

| Source | Frontend constructor | Rule |
|---|---|---|
| `val v`, `reg r`, `ereg e` | `Term.atom` of the corresponding `Expr`, also `lit`, `var`, `event` | Nat value, register lookup, event-register lookup |
| `skip` | `skip` | `Skip` |
| `assign r m` | `assign r (.atom m)` | LETT, empty effect |
| `read r l μ` | `load r ⟨l⟩ μ` | `Read` |
| `write l μ m` | `store ⟨l⟩ μ (.atom m)` | `store_atom` identifies `Write` |
| `fence μ` | `fence μ` | `Fence` |
| `ite m a b` | `ite (.atom m)` on translated arms | `Branch` on nonzero |
| `seq a b` | `seq` on translated operands | `Seq`, including S3 and S5 |
| `par a b` | `par` on translated operands | `Par`, same thread, right transformer |

All six IMM modes pass through. `Cell` wraps a positive location ID.
Registers and locations may have equal IDs and independent valuations.
The six Coq formula constructors `eqEE`, `eqLE`, `q`, `neg`, `disj`
and `ff` are reused unchanged. See the [core inventory](pwt.md) and
[MIT notices](../../../NOTICES/PwT/).

### Differences from the draft

Jeffrey, Riely, Batty, Cooksey, Kaysin and Podkopaev, [*The Leaky
Semicolon*, artifact evaluation draft][pdf], 645719 bytes, SHA-256
`05acd75b22a712bf67c42f210e913890915eb659925f239db8924fe5c9f6bb24`.

* §4.1 has the same eight statement forms, with address expressions on
  accesses. Values are finite and include 0 and 1. Pure expressions must
  include registers and values. The operator set is open. Memory-reference
  sugar requires a separate read per occurrence. Reads allow relaxed,
  acquire or SC, writes relaxed, release or SC, fences release, acquire
  or SC. §§1–8 assume single assignment. §9 permits reassignment.
* Fig. 1 gives unconditional termination for register assignment, and
  enabledness for writes. Def. 9.4 permits multiple alternatives, with
  guarded equality for W3 and guarded Q for R3. An acquiring read has
  termination equal to enabledness. Its no-guard fallback quantifies
  inside the transformer. Coq quantifies over fallback registers outside
  the equivalence, uses entailment for R3 and W3, requires possible write
  values, and tests **acquiring and empty** in R5. In fact Coq reads
  are nonempty and terminate by `read_nonempty` and `read_terminates`.
* This frontend keeps the Coq rules. Computed addresses (Def. 9.6),
  CAS/FADD/EXCHG (Def. 9.3), memory-reference sugar, loops and the
  draft's distinct finite-domain judgments are outside its coverage.

## Pure operators and their meaning

[Term][tdefs] adds one constructor, `ifEq a b yes no`. Equality,
nonzero selection and Boolean negation, conjunction and disjunction
are derived trees. Boolean results are 0 or 1. `byte` injects a
`UInt8` into the source Nat sort. `byteAdd t k outside` expands 256
cases for addition of a constant modulo 256. Larger inputs take the
explicit fallback. `eval_byteAdd` covers both cases. These operators
are frontend choices. Unbounded arithmetic is outside the language.
The expansion and symbolic lowering can duplicate subtrees.

`eval_support` needs agreement only on the listed registers and event
registers. Both arms contribute occurrences. `source_support` also
accounts for destinations in the Coq statement lists. `eval_bind`,
`eval_substReg` and `eval_substEvent` evaluate replacements in the
incoming world. `eval_lower` lifts value-dependent tests to core
formulas. `assignPT_test` relates that lowering to deep substitution.

`assign_effect` gives an empty event list, true termination and a
register update for every index and postcondition. `store_effect`
updates the location and Q, even if termination is false. W4 evaluates
enabledness in the incoming world. Both RHSs must omit event registers,
including in untaken arms. A statement guard may use event registers.
`conditional_result` and `stored_result` construct specific models.
`prefix_assignment` prefixes any suffix result by an assignment and
computes the resulting preconditions, transformer and termination in
the updated world. The regressions apply it to `incrementAndPublish`.
`Result` retains all models allowed by the rules.

## Interfaces

* `Names` maps register, location and event names independently.
  `formula_pull` and `eval_rename` give evaluation under the pulled-back
  world. `test_rename` preserves compiled guards. `assignPT_rename` and
  `storePT_rename` require injectivity only on the updated name space.
  `renamed_result` connects renamed source syntax to the core judgment.
  These laws leave transport of entire models to clients.
* `Shared.source` and `shared_result` specify the PwT side of a
  [SPARC command][sparc] translation. Take `Cell` locations and
  `UInt8` values. Map `put x v` to SPARC `assign x (.val v)` and
  `copy x y r` to `assign x (.var y)`. Preserve `skip`, `seq` and
  `par`. The PwT copy reads into the supplied scratch register and
  writes its value, both relaxed. The register remains observable.
  Scratch freshness, byte-range assumptions on reads, hiding local state
  and comparison of the two memory models remain bridge obligations.

## Reproduce

The [regressions][tests] cover overflow, the non-byte fallback, symbolic
assignment and branching, a disabled release store, the two dependency
choices of a relaxed copy and event-register admissibility.

```sh
make check CHECK_TARGETS='+Silmaril.Semantics.PwT.Frontend.Thms +Silmaril.Proofs.Semantics.PwT.Frontend.Examples'
lake env leanchecker --fresh Silmaril.Proofs.Semantics.PwT.Frontend.Examples
```

[defs]: ../../../Silmaril/Semantics/PwT/Frontend/Defs.lean
[cmd]: ../../../Silmaril/Semantics/PwT/Frontend/Thms.lean
[terms]: ../../../Silmaril/Semantics/PwT/Frontend/Terms/Thms.lean
[tdefs]: ../../../Silmaril/Semantics/PwT/Frontend/Terms/Defs.lean
[den]: ../../../Silmaril/Semantics/PwT/Denotation/Defs.lean
[tests]: ../../../Silmaril/Proofs/Semantics/PwT/Frontend/Examples.lean
[sparc]: ../../../Silmaril/Semantics/SparcTso/ProgramOrder/Defs.lean
[src]: https://github.com/weakmemory/pwt/tree/db71212434a3d661a882c150458b4337ed68589e/src
[lang]: https://github.com/weakmemory/pwt/blob/db71212434a3d661a882c150458b4337ed68589e/src/Language.v
[form]: https://github.com/weakmemory/pwt/blob/db71212434a3d661a882c150458b4337ed68589e/src/Formula.v
[sem]: https://github.com/weakmemory/pwt/blob/db71212434a3d661a882c150458b4337ed68589e/src/Semantics.v
[pdf]: https://github.com/weakmemory/pwt/blob/db71212434a3d661a882c150458b4337ed68589e/paper.pdf
