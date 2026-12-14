# WHILE in the Isotope iteration models

Commands return unit. The left guard result exits and the right result enters
the body. A guard is a computation. Its effects survive either outcome.
Sequence waits for its first command, and a loop retests after every completed
body, including a body that joins two branches.

## Model interfaces

* [Elgot](../../../../Semantics/Elgot/Defs.lean) supplies a chosen
  `Iterate`. The lawful interface adds fixpoint, naturality, codiagonal
  and pure uniformity. [The WHILE equations](Thms.lean) use fixpoint to
  unfold once. An `Elgot.Embedding` preserves the choice of solution.
* [The tier interpreter](../../LetPar/Interpretation/Defs.lean) accepts
  an explicit `Parallel.ParOp`. [ParallelPairing](../../../../Semantics/Elgot/Parallel/Defs.lean)
  also certifies symmetry, associativity, pure-map naturality and the unit
  law. The loop equation for a fork needs only the operation. Symmetry of
  the fork needs a law. Translation of a fork requires product preservation.
  Nothing distributes iteration over two independently tested branches.
* [LetIter](../../LetIter/Thms.lean) has exact and proof-relevant typing.
  [LetParIter](../Thms.lean) embeds the native fragment and gives soundness
  for [generated equations](../Equations/Defs.lean) at fixed derivations.
  Its [categorical evaluator](../Categorical/Defs.lean) uses a strong Elgot
  Freyd category and an ordered parallel product. The two additional
  [diagrams](../Categorical/Laws/Defs.lean) concern context copying and
  pure case analysis. [Categorical soundness](../Categorical/Soundness/Thms.lean)
  also needs a central diagonal, pure primitives at the pure effect and
  fixed native soundness.

## Finite results and divergence

Unfolding does not imply leastness. For `StateT σ Part`, the existing
[partial iteration](../../../../Semantics/ElgotMonads/Thms.lean) chooses the
least relation closed under exit and feedback. `returns_iff_fuel` quantifies
over **all finite bounds** on outer guard visits. Exhausting one bound does
not establish divergence. `Part.none` collapses a nonreturning guard, a
nonreturning body and infinitely many successful back edges. This model
records no infinite trace, scheduling policy or fairness property.

The [counter example](Examples/Thms.lean) starts both branches at the same
integer and sums their changes. This is an explicit snapshot operation
for the example. No parallel coherence or shared-memory adequacy theorem
is required or claimed for it. The guard writes even on exit.

Run `lake build --wfail +Silmaril.SSA.Isotope.LetParIter.While.Examples.Thms`.
