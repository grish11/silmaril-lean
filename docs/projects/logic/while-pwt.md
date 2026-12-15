# Deep PwT queries and comparisons in parallel WHILE

Import [PwT.Thms](../../../Silmaril/Logic/WhileInstitution/PwT/Thms.lean).
The namespace is `Silmaril.Logic.WhileInstitution.PwT`. For any
[deep sentence](pwt-deep-institution.md) `φ` and PwT model `M`, the law
`results_embed` reads

```lean
results M (embed φ) = some (PwTInstitution.Deep.results M φ)
```

This includes the binding, candidate set, thread and completeness filter.
The outcomes are the original named PwT models, including dependencies,
preconditions, termination and indexed transformers.

## Which programs have a meaning here?

`Program` is the shared `PCmd Op Term`. Sequence, branch and parallel
composition retain their order and bracketing at every depth. The four
leaves carry register assignment, memory load, memory store and fence.
Terms (including equality selection and event registers), cells and modes
survive unchanged. A command leaf makes no atomicity guarantee.

* `decode_eq_some_iff` characterizes the inverse of `encode`.
  `decode_isSome` identifies its domain with the loop-free trees.
* `check S α p full` also checks both name vocabularies. The theorem
  `check_eq_some_iff` identifies the unique deep sentence on success.
  `ofProgram` builds a query over the unrestricted vocabulary.
* For scoped queries, `results_isSome` identifies translation success.
  A loop anywhere yields `none`, even in a dead arm. A valid command
  with no admitted result gives `some ∅`. Neither satisfies the query.

## Change of signature

`encode_rename` and `decode_rename` commute with mapping the two
alphabets. On scoped queries, `translate` renames registers and cells
and preserves physical event identifiers. `results_translate` gives
equality with the results after model reduct, including failure.
`deepToWhile` is a comorphism from the deep existential institution
to `queryInstitution`. It keeps the model category and its arrows.
Every source model is its own expansion, so `deepToWhile_faithful`
reflects semantic consequence for arbitrary premises.

This gives a syntactic presentation of the fixed-location PwT frontend.
Command trees and each result's event list are finite. The set of
admitted results need not be finite. No loop execution, infinite trace
or operational adequacy theorem is supplied. The
[initialized-copy separation](pwt-sparc-assignments.md) still applies.

## Equations and refinements

Import [PwT.Comparison](../../../Silmaril/Logic/WhileInstitution/PwT/Comparison.lean).
For a fixed PwT model `M`, `holds_embed_iff` and the bundled law
`sat_comparisons_iff` give both directions for every comparison.

| Shared WHILE sentence | Exact condition in the deep model |
| --- | --- |
| `.eq (embed a) (embed b)` | `Deep.results M a = Deep.results M b` |
| `.le (embed impl) (embed spec)` | `Deep.results M impl ⊆ Deep.results M spec` |

The two queries can have different threads and completeness filters.
For queries written directly in WHILE, run `checkComparison` first.
It returns a deep comparison exactly when both operands are in the
image of `embed`. It checks syntax and does not decide set inclusion.
`holds_of_checkComparison` transfers satisfaction on success.

The total model `observations M` reports `.unsupported` on failure.
On success it reports `.supported` and one `.result P` per admitted
model. The two status markers make rejection incomparable with even
an empty successful result set. Two rejections still have equal
observations. The checker rejects that comparison, and neither marker
witnesses existential satisfaction.

The comorphism `comparisons O` uses the sentence functors of the two
existential institutions as program functors for
[WHILE comparisons](../../../Silmaril/Logic/WhileInstitution/Thms.lean).
Its models are arbitrary observation assignments in discrete categories.
Injectivity gives `comparisons_faithful` for every observation type.
The concrete transfer above uses exact result agreement and the fact
that tagging preserves and reflects both relations.

## Byte assignments to memory

Import [PwT.Bytes.Thms](../../../Silmaril/Logic/WhileInstitution/PwT/Bytes/Thms.lean).
`byteInstitution` is the shared parallel comparison institution at
one fixed signature. Its trees have type `PProgram Loc UInt8 Empty`.
`decodeBytes` accepts skip, literal stores, variable copies, sequence
and parallel composition. Projection by `byteProgram` recovers the
original tree on success. Binary expressions, branches and loops
fail. In this alphabet, assignment targets are **memory locations**.

A copy lowers to a relaxed load into a caller-supplied register
followed by a relaxed store. The path selects the register at each
occurrence. No freshness, atomic copy or equivalence between scratch
choices is assumed. `byteObservations` requests complete results.
For two successful decodes, `byte_eq_iff` and `byte_le_iff` identify
the comparisons with equality and inclusion of the exact deep sets.

`byte_put_iff` fixes the write label to the literal's natural value.
For distinct locations, `byte_initialized_iff` characterizes the
complete single-read test for `x := b; y := x`. The loaded and
stored labels coincide. Without the dependency they must equal
`b.toNat`. With it, the labels can differ from the initializer.
The labels themselves range over PwT naturals.

`byte_initialized_gap` carries over the [separation in
#11727](https://github.com/hiloopai/silmaril-lean/pull/11727).
For example, after initialization at 7 the dependency permits the
pair (9, 9) in PwT. The SPARC TSO label test excludes that pair for
every initial partial memory. This is a comparison of specific label
tests. There is no cross-backend equivalence or general simulation.

## Checks

The [examples](../../../Silmaril/Proofs/Logic/WhileInstitution/PwT/Examples.lean)
exercise nested forks, a loop in an unselected arm and a restricted vocabulary.
The [comparison regressions](../../../Silmaril/Proofs/Logic/WhileInstitution/PwT/Comparisons.lean)
check rejection, the direction of refinement and the initialized copy.

```sh
make check CHECK_TARGETS='+Silmaril.Logic.WhileInstitution.PwT.Thms +Silmaril.Proofs.Logic.WhileInstitution.PwT.Examples +Silmaril.Proofs.Logic.WhileInstitution.PwT.Comparisons'
lake env leanchecker --fresh Silmaril.Proofs.Logic.WhileInstitution.PwT.Examples
lake env leanchecker --fresh Silmaril.Proofs.Logic.WhileInstitution.PwT.Comparisons
```
