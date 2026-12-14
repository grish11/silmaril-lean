# Deep PwT queries in parallel WHILE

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

## Checks

The [examples](../../../Silmaril/Proofs/Logic/WhileInstitution/PwT/Examples.lean)
exercise nested forks, a loop in an unselected arm and a restricted vocabulary.

```sh
make check CHECK_TARGETS='+Silmaril.Logic.WhileInstitution.PwT.Thms +Silmaril.Proofs.Logic.WhileInstitution.PwT.Examples'
lake env leanchecker --fresh Silmaril.Proofs.Logic.WhileInstitution.PwT.Examples
```
