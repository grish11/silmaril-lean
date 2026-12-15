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

## Shared WHILE entry points

[Pomset.While.Shared](../../../Silmaril/Semantics/Pomset/While/Shared/Thms.lean)
uses the existing sequential and parallel syntax folds. `parallel_toPar`
preserves the sequential interpretation. Mapping leaves and guards
precomposes their handlers, as `sequential_map` and `parallel_map` show.
The generic handlers can interpret extension leaves.

[SparcTso.WhilePO.Shared](../../../Silmaril/Semantics/SparcTso/WhilePO/Shared/Thms.lean)
uses the [unfenced syntax translation](../../../Silmaril/Semantics/While/SparcTso/Syntax/Thms.lean)
on assignment-only trees (`Empty` extension alphabet).
`parallel_eq_denote` commutes with translation for arbitrary leaf and test
meanings. With the program-order meanings, `program_eq_ppo`,
`sequential_eq_ppo` and `program_fromCmd` give equality of concrete
languages in both presentations. [WhileSC.Shared](../../../Silmaril/X86/MemoryModel/PomsetRun/WhileSC/Shared/Thms.lean)
transports finite and infinite observations without changing the SC model.
With decidable thread and address equality, `finishes_iff_word_completes`
uses the [SC word bridge](../../../Silmaril/X86/MemoryModel/BrookesSC/While/Thms.lean).
Finite completion is equivalent to a linearization licensed by the translated
program and contiguous completion of `Word.eval scLetter` on that same
event list between the specified heaps. This gives no equality of shuffled
command denotations or full abstraction.
The [PwT assignment comparison](../logic/pwt-sparc-assignments.md) concerns
different observations of a restricted fragment.

The [quotation regression](../../../Silmaril/Proofs/X86/MemoryModel/PomsetRun/WhileSC/Shared/Examples.lean)
interprets `while%[while x = 0 do { x := 1 }]` at `Program String UInt8 Empty`.
From a heap with zero at x, the first test succeeds, the body writes one
and the second test exits. The trace retains all three literal skips.

```sh
lake build --wfail +Silmaril.Proofs.X86.MemoryModel.PomsetRun.WhileSC.Shared.Examples
lake env leanchecker --fresh Silmaril.Proofs.X86.MemoryModel.PomsetRun.WhileSC.Shared.Examples
```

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

## Constructing a full schedule

[Infinite schedules](../../../Silmaril/Machine/PomsetRun/While/Infinite/Thms.lean)
gives the following rules for any machine.

* `omegaRun_of_runs` assembles specified finite words for consecutive
  blocks. The endpoint of each run is the start of the next. Every word
  has positive length. The sum of the preceding lengths gives each block's
  offset. The proof enumerates all positions, transports the enumeration
  through the linearizations and joins the corresponding state paths.
  Every supplied action and boundary state is preserved, even with silent
  actions and variable block lengths.
* `runsForever_loop` applies this sufficient condition to true-test/body
  rounds. It does not cover divergence inside one round.
  `runsForever_loop_iff` excludes bounded unrollings when every guard and
  body choice has finite carrier. It retains the full ω schedule requirement.
* `runsForever_seq_left` preserves the path and actions of an infinite
  left operand if the right language has a member.
  `runsForever_par_iff` partitions natural-number positions between the
  two occurrence sets, respecting each order and checking all actions
  against one shared path. A finite peer must also be fully covered.

[Infinite sequencing](../../../Silmaril/Machine/PomsetRun/While/Sequence/Thms.lean)
gives the exact disjunction `runsForever_seq_iff` for a specified stream
and path. Either the left runs forever and the right language has a member,
or some finite prefix fully schedules a left member and the right runs
forever from the cut. In the second case every prefix transition must hold
on the specified path. The cut is the position of the first right occurrence
and can be zero for an empty left pomset. `runsForever_unroll_succ` applies
both cases to divergence inside the body of a bounded unrolling. It requires
a selectable continuation but no execution of that continuation.

[SC locality](../../../Silmaril/X86/MemoryModel/PomsetRun/WhileSC/Locality/Thms.lean)
separates two claims on a chosen word or stream. Absence of writes to a
cell preserves its value. If there are also no reads of that cell, one
may change its value throughout the run and retain the same instructions.
These hypotheses concern the chosen execution, without restricting
unselected branches or granting exclusive ownership.

The [counter regression](../../../Silmaril/Proofs/X86/MemoryModel/PomsetRun/WhileSC/Counter.lean)
constructs an infinite run of `while true do x := x + 1`. Four instructions
per round include two fences for the literals. Every fourth state is the
next counter heap, including the first wrap from 255 to 0. A second byte
is unchanged at every step. No finite completion exists from any heap.

## Reproduce

```sh
lake build --wfail +Silmaril.X86.MemoryModel.PomsetRun.WhileSC.Thms +Silmaril.Proofs.X86.MemoryModel.PomsetRun.WhileSC.Interference
lake env leanchecker --fresh Silmaril.Proofs.X86.MemoryModel.PomsetRun.WhileSC.Interference
lake build --wfail +Silmaril.Proofs.X86.MemoryModel.PomsetRun.WhileSC.Counter
lake env leanchecker --fresh Silmaril.Proofs.X86.MemoryModel.PomsetRun.WhileSC.Counter
lake build --wfail +Silmaril.Machine.PomsetRun.While.Sequence.Thms
lake env leanchecker --fresh Silmaril.Machine.PomsetRun.While.Sequence.Thms
```
