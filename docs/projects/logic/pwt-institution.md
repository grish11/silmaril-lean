# A PwT institution for program denotations

Can a statement have a complete named result with a specified load, store and
dependency? The [copy example][examples] answers this question before and
after a change of vocabulary. Both institutions use the library's
[`Inst`][inst] and [room functors][basic]. The public namespace is
`Silmaril.Logic.PwTInstitution`. Below, `PwT` abbreviates
`Silmaril.Semantics.PwT`.

## Interface for a frontend

Import [`Silmaril.Logic.PwTInstitution.Thms`][laws]. Use the existing
[`PwT.Stmt`][syntax] tree directly. For `x := e`, lower a register destination
to `.assign r m` and a memory destination to `.write x μ m` with an explicit
mode. A load is `.read r x μ`. The existing `PwT.Expr` has literals,
registers and event registers. Coq-backed assignment and write require
`m.usedERegs = []`. Values are the source semantics' natural numbers.
A concrete byte literal `b : UInt8` embeds as `.val b.toNat`.

| Declaration | Type or contract |
|---|---|
| [`ofStmt`][defs] | `PwT.ThreadId → PwT.Stmt → Bool → Sentence concrete` |
| `Sentence.mk` | `(α : PwT.ThreadId) → (s : PwT.Stmt) → Scoped S s → Bool → Sentence S` |
| `Scoped` | `Signature → PwT.Stmt → Prop`, decidable from `usedRegs` and `usedLocs` |
| `rename` | `(S ⟶ T) → PwT.Stmt → PwT.Stmt` |
| `translate` | `(S ⟶ T) → Sentence S → Sentence T` |
| `Model.mk` | `(S ⟶ concrete) → Set PwT.Model → Model S` |
| `Model.reduct` | `(S ⟶ T) → Model T → Model S` |
| `coqInstitution` | `Silmaril.Logic.Institution.Inst` |

The Boolean requests completeness when true. With `inclusion S` and
singleton admission `{P}`, `singleton_iff` recovers the underlying
membership and optional completeness test. In particular, `ofStmt_iff`
identifies closed satisfaction with `PwT.Denotes α s P` and `assign_iff`
with `PwT.Assign P r m`.

A separate syntax with lowering `lower` can use `ofStmt α (lower p) full`.
For scoped translation, prove `Scoped S (lower p)` and
`lower (map f p) = rename f (lower p)`. Then `translate` gives the same
sentence with the same thread and completeness flag. This is a syntax
obligation for that frontend. The institution already proves satisfaction
for the lowered tree.

## Change of vocabulary

A [signature][defs] declares registers and locations independently using
Boolean predicates on positive identifiers. Each arrow embeds the declared
names of each sort into the target. This preserves distinctions even when
a program requires two distinct locations. A model binds both sorts into
the concrete PwT vocabulary and admits a set of named PwT results. Model
arrows keep the binding and enlarge that set. `results_mono` proves that
witnesses persist along these arrows. The unrestricted set asks about all
results. A predicate on labels or order selects a particular observation.

For `f : S ⟶ T`, translation traverses the actual statement. Reduct
precomposes the target binding with `f` and keeps the candidate set.
Thread, event and event-register names are fixed. The [structural proof][proof]
tracks both name lists. `rename_comp` needs scope because `resolve` leaves
undeclared names unchanged. On scoped input the two ways of binding a
statement produce **equal concrete syntax**. Consequently
[`results_translate`][laws] gives equality of the entire sets of admitted
denotations. `satisfaction` takes nonemptiness. `translate_id`,
`translate_comp`, `reduct_id` and `reduct_comp` give the room functor laws,
including the action on model arrows. Use `sentenceFunctor`, `modelFunctor`
or `ClassicInstitution.ofRoomFunctor` on the bundled institution's `.I`.

The [PwT model][model] already contains a labelled pomset, occurrence
index, preconditions, indexed transformers and termination formula.
[Pomset embeddings and refinements][core] and [substitution][bind] operate
on occurrences and labels. They give no transport of those logical fields.
Here the concrete model is shared across vocabularies. Equivariance under
a permutation of the *physical* world would require a separate transport
of formulas, transformers and derivations.

## Semantic coverage and regressions

* `coqInstitution` uses the existing [`Denotes`][den] and `Model.Complete`
  unchanged for all eight statement constructors at one thread. It does
  not interpret a whole thread map, require fulfillment, or assert
  realizability by a machine schedule.
* Import [`Silmaril.Logic.PwTInstitution.Draft.Thms`][draft] for
  `draftInstitution : PwT.DraftRead → PreScope → Inst`.
  [`draftDenotes`][draftdefs] uses the finite-domain [relaxed leaf sets][leaves]
  and their existential `seqSet` at each sequence node. Choose `.carrier`
  for `SeqOn` or `.total` for `SeqTotal`. Completeness is `CompleteOn`.
  Only relaxed reads, relaxed literal stores and their binary sequences
  have witnesses. All other constructors yield the empty set.
  `draft_ofStmt_iff` retains the specified bracketing.
* In the [checked examples][examples], `move_ne_inclusion` and `translated`
  send register 1 to 4 and locations 1 and 2 to 8 and 9.
  `copy_target` and `copy_reduct` use [`Copy.possible_iff`][copy].
  With initializer 0 and read and destination-write labels 1, a complete
  result with the single-read observation exists exactly when the edge
  is present. `assignment_bindings` distinguishes two bindings of the
  same event-free assignment by testing a postcondition on register 4.
* `draft_store` checks a positive witness. `draft_separation` transfers
  [`read_read_store_separates`][sep] under its explicit hypotheses for
  both choices of S3. No associativity law for draft sequencing is used.

The [source inventory][inventory] describes the representation changes
from [weakmemory/pwt][src] at `db71212434a3d661a882c150458b4337ed68589e`
and the draft of *The Leaky Semicolon* (Jeffrey et al., POPL 2022).
The institution construction is new. It adds no claim of a Coq-to-Lean
translation theorem.

## Reproduce

Use the [repository setup][setup] and pinned Lean and Lake dependencies.
From the root of the checkout run

```sh
lake build --wfail +Silmaril.Logic.PwTInstitution.Thms \
  +Silmaril.Logic.PwTInstitution.Draft.Thms \
  +Silmaril.Proofs.Logic.PwTInstitution.Examples
lake env leanchecker --fresh Silmaril.Proofs.Logic.PwTInstitution.Examples
```

[inst]: ../../../Silmaril/Logic/Institution/Morphism.lean
[basic]: ../../../Silmaril/Logic/Institution/Basic.lean
[defs]: ../../../Silmaril/Logic/PwTInstitution/Defs.lean
[laws]: ../../../Silmaril/Logic/PwTInstitution/Thms.lean
[proof]: ../../../Silmaril/Proofs/Logic/PwTInstitution/Laws.lean
[examples]: ../../../Silmaril/Proofs/Logic/PwTInstitution/Examples.lean
[syntax]: ../../../Silmaril/Semantics/PwT/Language/Defs.lean
[model]: ../../../Silmaril/Semantics/PwT/Model/Defs.lean
[core]: ../../../Silmaril/Semantics/Pomset/Core/Defs.lean
[bind]: ../../../Silmaril/Semantics/Pomset/Substitution/Thms.lean
[den]: ../../../Silmaril/Semantics/PwT/Denotation/Defs.lean
[copy]: ../../../Silmaril/Semantics/PwT/Copy/Thms.lean
[draft]: ../../../Silmaril/Logic/PwTInstitution/Draft/Thms.lean
[draftdefs]: ../../../Silmaril/Logic/PwTInstitution/Draft/Defs.lean
[leaves]: ../../../Silmaril/Semantics/PwT/DraftFragment/Defs.lean
[sep]: ../../../Silmaril/Semantics/PwT/DraftFragment/Thms.lean
[inventory]: ../systems/pwt.md
[src]: https://github.com/weakmemory/pwt/tree/db71212434a3d661a882c150458b4337ed68589e/src
[setup]: ../../../README.md
