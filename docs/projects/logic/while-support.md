# WHILE identifier occurrences and fork warnings

[Definitions][defs] and [laws][thms] live in
`Silmaril.Logic.WhileInstitution.Support`. The analyzer uses the shared
[expression syntax][expr], the two command folds and [execution access kinds][effects].

```lean
import Silmaril.Logic.WhileInstitution.Support.Thms

open Silmaril.Semantics.While Silmaril.Logic.WhileInstitution.Support

example :
    let p : PProgram Nat UInt8 Empty :=
      .par (.atom (.assign 0 (.val 7))) (.atom (.assign 1 (.var 0)))
    let s := summarizePar Empty.elim p
    s.accesses .read = [0] ∧ s.accesses .write = [0, 1] ∧
      s.Warns 0 ∧ ¬ s.Warns 1 ∧ s.HasWarning := by decide
```

## What the fold counts

`valueReads` and `guardReads` collect variable leaves from both operands
of every binary node. Literals contribute nothing. Operators are opaque.
Expressions have no syntactic writes. `atomAccesses` counts the assignment
target once as a write and the right-hand side as reads. Each opaque command
uses a caller-supplied enumeration `extra : X → Occurrences ι`, one finite
list per kind. Only declared identifiers of extension commands are visible.

`summarize` and `summarizePar` share all sequential handlers. Lists retain
duplicates in tree order within each kind. Membership in `support s.accesses`
means membership in either list. The fold visits both conditional arms and
visits each loop guard and body once. These counts describe syntax even for
dead branches, short-circuited operands and loops that run forever.

`s.forks` records the two whole-branch footprints of each explicit parallel
node, including nested forks. `s.Warns x` holds if a pair overlaps at
`x` with a write on at least one side (`conflict_iff`, `Summary.warns_fork`).
Read/read overlap is harmless for this test. `s.HasWarning` is equivalent
to `∃ x, s.Warns x`. Both queries are decidable with `DecidableEq ι`.
No enumeration of the identifier type is needed.

## Transport

* `summarizePar_toPar` preserves the entire sequential summary. Its fork list
  is empty.
* `valueReads_map` and `guardReads_map` map every occurrence. For atoms and
  programs, require `extra' (h a) = rename f (extra a)` for each extension
  leaf. This preserves both order and multiplicity. `summarize_map` and
  `summarizePar_map` transport the whole summary, including fork pairs.
* `Summary.mem_accesses_map` and `Summary.mem_support_map` give direct
  images under arbitrary identifier maps. `Summary.warns_map` preserves
  warnings. With injective `f`, `Summary.warns_map_image` gives exactly
  the image, and `summarizePar_hasWarning_map_iff` preserves and reflects
  the global test. The extension map `h` need not be injective.
* `merging_creates_warning` maps two distinct assignment targets to one.
  The resulting write/write warning has no source warning.

## Mutual refinement can change support

The [dead-fork example][dead-fork] quotes two `PProgram String UInt8 Empty`
trees with `while%`. Both have a literal false guard and a skip in the
else arm. The first has `x := x ∥ x := x` in the then arm. The second has
only `skip` there.

In [Kavanagh and Brookes' unbuffered program order, §3.2][paper],
`same_program_order` proves that both translated `toCmd` trees denote
the singleton pomset language containing the guard's skip followed by
the else arm's skip. Via [`program_eq_ppo`][ppo], `mutual_refinement`
proves both WHILE `.le` sentences in this model.

`different_support` counts two reads and two writes of `x` in the
first tree and a fork warning at `x`. The second has empty support and
no warning. Thus refinement here can add or remove syntactic accesses
and warnings. This example makes no execution-race claim.

## Relating warnings to executions

A warning makes no claim that both accesses occur together or are unordered.
For the converse direction, `Summary.raceFree_of_no_warning` requires
`CoversConcurrent` for **every admitted execution**. Each concurrent pair
on one resource must have matching kinds and resources on opposite sides
of some recorded fork. This sufficient condition also covers read/read pairs.
Use resource identities that account for aliasing and the backend's actual
thread and order observations.

The [examples][examples] include a single opaque atom whose declared writes
cover both events of an internal race. It has no fork. An asynchronous command
can also outlive a sequential boundary. Access coverage alone cannot justify
fork coverage. No backend discharges that obligation here. The theorem permits
infinite event types, but a premise proved only for finite runs yields no
conclusion for other runs. The [SPARC and PwT models][comparison] remain separate.

## Checks

```sh
make check CHECK_TARGETS='+Silmaril.Logic.WhileInstitution.Support.Thms +Silmaril.Proofs.Logic.WhileInstitution.Support.Examples'
lake env leanchecker --fresh Silmaril.Proofs.Logic.WhileInstitution.Support.Examples
```

Check the semantic example separately to keep its imports out of the analyzer.

```sh
make check CHECK_TARGETS='+Silmaril.Proofs.Logic.WhileInstitution.Support.DeadFork'
lake env leanchecker --fresh Silmaril.Proofs.Logic.WhileInstitution.Support.DeadFork
```

[defs]: ../../../Silmaril/Logic/WhileInstitution/Support/Defs.lean
[thms]: ../../../Silmaril/Logic/WhileInstitution/Support/Thms.lean
[expr]: ../../../Silmaril/Semantics/While/Expressions/Defs.lean
[examples]: ../../../Silmaril/Proofs/Logic/WhileInstitution/Support/Examples.lean
[effects]: while-effects.md
[comparison]: pwt-sparc-assignments.md
[dead-fork]: ../../../Silmaril/Proofs/Logic/WhileInstitution/Support/DeadFork.lean
[ppo]: ../../../Silmaril/Semantics/SparcTso/WhilePO/Shared/Thms.lean
[paper]: https://doi.org/10.23638/LMCS-15(2:10)2019
