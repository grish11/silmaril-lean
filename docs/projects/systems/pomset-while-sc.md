# Guarded WHILE over labelled pomsets

## Which Brookes model?

| Source | Carrier and scope |
| --- | --- |
| Ryan Kavanagh and Stephen Brookes, [*A Denotational Semantics for SPARC TSO*](https://doi.org/10.23638/LMCS-15(2:10)2019), LMCS 2019, [v4](https://arxiv.org/abs/1711.00931v4) §§2.1, 3.1–3.2 | Occurrence orders with action labels. This backend generalizes the program-order clauses before quotienting. The [source inventory](sparc-tso-while.md) pins the archive, PDF and TeX (lines 340–397). Buffer threading, footprints and phases in §§3.3–3.6 are separate semantics. |
| Stephen Brookes, [*Full Abstraction for a Shared-Variable Parallel Language*](https://doi.org/10.1006/inco.1996.0056), Information and Computation 1996, §6 | Terminating store-pair traces closed under stuttering and mumbling. The [finite algebra](../logic/sc-brookes.md) and [least-fixed-point iteration](../logic/sc-brookes-iteration.md) use this carrier. The [author's scan](https://www.cs.cmu.edu/~brookes/papers/FullAbstractionSharedVariable.pdf) has SHA-256 `3899a77e5d500546dffff5eeb4743b6022c09f5f75e9d9c68f2c36c34e664cc4`. |

The [tree comparison](../logic/brookes-tree-sc-closed.md) starts from completed
read/write paths. The [word interpretation](../logic/brookes-concurrent-words.md)
requires a commutation proof to descend through independent swaps.
[Brookes.Divergence](../../../Silmaril/Semantics/Brookes/Divergence/Defs.lean)
tracks silent and visible steps of control machines. None of these results
identifies saturated store traces with labelled partial orders. The comparisons
below use the [pomset machine bridge](../pomset-runs.md).

## Interfaces and comparisons

* [Pomset.While](../../../Silmaril/Semantics/Pomset/While/Defs.lean) accepts
  languages (sets of concrete pomsets) over any alphabet. A guard supplies a
  language for each Boolean outcome. Either may be empty. Each test chooses
  its own member. There is no snapshot or atomic-test requirement.
* [SparcTso.WhilePO](../../../Silmaril/Semantics/SparcTso/WhilePO/Thms.lean)
  folds the existing command tree with supplied leaf and guard meanings.
  `program_eq_ppo` proves exact equality using the existing skip, assignment
  and expression clauses, including parallel operand evaluation. No δ deletion
  or choice of representatives is necessary.
* [PomsetRun.While](../../../Silmaril/Machine/PomsetRun/While/Thms.lean)
  observes a language through an existing `Model`. Finite sequencing splits
  output at an intermediate state. Parallel splits labels by branch and
  checks the entire interleaving on **one** path. Steps may emit empty lists.
  No disjointness, commutation or external environment gaps are assumed.
* [WhileSC](../../../Silmaril/X86/MemoryModel/PomsetRun/WhileSC/Thms.lean)
  uses `scProgram` on total homogeneous heaps with decidable address equality.
  `finishes_iff` keeps the instruction word and both endpoints.
  `finishes_iff_scRuns` hides the final heap and recovers exactly the existing
  trace set. Thread IDs survive in the trace but are unconstrained by the
  program-order labels. Skip matches a fence, even in a literal.
  `runsForever_iff` keeps the instruction stream, schedule requirement on
  a member of this particular program, and all SC heap transitions.

The [UInt8 interference example](../../../Silmaril/Proofs/X86/MemoryModel/PomsetRun/WhileSC/Interference.lean)
runs `while x == x do skip` alongside `x := 1` from zero. The first guard
reads 0 and 1 around the peer write and exits. Its two-load projection cannot
execute alone. A load reads the current cell and a store updates just its
address. Locality of a store does not make a whole guard atomic.

## Finite and infinite observations

Sequencing selects both operands. If the left carrier is infinite, the
result is isomorphic to the left alone. An empty right **language** still
prevents selection. In `omegaSeq` all blocks are chosen, but an occurrence
survives only when all earlier blocks are finite. One infinite body can
therefore prevent every subsequent guard from occurring, even in a bounded
unrolling with a syntactically selected final false test.

[Occurrence progress](../../../Silmaril/Semantics/Pomset/While/Thms.lean)
proves that nonempty true tests make every ω-unrolling infinite. Without
progress, infinitely many empty blocks can have empty carrier.
`guard_nonempty` discharges progress for SPARC, even on literal guards.
`finishes_while_iff` therefore selects precisely the executable bounded
unrollings. Execution still checks every load value.

`RunsForever` requires one bijective schedule and coherent path. Its
`prefixes` theorem keeps the same member and boundary states for every
length. The underlying `OmegaRun.toInfRuns` preserves output batches.
Arbitrary executable prefixes do not imply a path. Surjectivity covers
the selected occurrences only. No fairness, hardware progress, contextual
adequacy or equivalence with phased TSO is asserted.

## Reproduce

```sh
lake build --wfail +Silmaril.X86.MemoryModel.PomsetRun.WhileSC.Thms +Silmaril.Proofs.X86.MemoryModel.PomsetRun.WhileSC.Interference
lake env leanchecker --fresh Silmaril.Proofs.X86.MemoryModel.PomsetRun.WhileSC.Interference
```
