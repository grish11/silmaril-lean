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
integer and sums their changes. The guard writes even on exit.
[The separation proof](Examples/Separation/Thms.lean) verifies all monadic
pairing laws. The join returns exactly when both branches return from the
original input. A loop around the fork exits at 9. Moving the loop inside
each branch produces 19. Soundness then rules out a generated equality of
these two lowered programs. This is a counter model with signed integer
changes. It asserts neither shared-memory adequacy nor ordered interchange.

Run `lake build --wfail +Silmaril.SSA.Isotope.LetParIter.While.Examples.Thms`.

## From syntax to models

[The translation](Translation/Defs.lean) folds the shared
[sequential and parallel trees](../../../../Semantics/While/Syntax/Defs.lean).
Use `lower c .nil` or `lowerPar c .nil` for the term and its exact typing
derivation. `model a g` implements the two instruction sorts. The order of
the WHILE arms is yes/no. The order of the Isotope case arms is no/yes.
No leaf is classified as pure, and closed syntax can still read and modify
state through primitives. The [compiler laws](Translation/Thms.lean) apply
under arbitrary binders. They include syntax-level commutation with
`Cmd.toPar`, execution agreement, and preservation of whole programs under
iteration-preserving embeddings. The extra product equation for an embedding
only concerns pairs of unit computations.

| Presentation | What the comparison proves |
| --- | --- |
| [Generated equations](Equations/Thms.lean) | Native term equivalence and mixed equivalence at exact witnesses each unfold a loop with the seed, case and renamed residual body. Guard and body equations under the respective binders lift through feedback. Generated equivalence implies equality of closed WHILE computations in lawful Elgot models, with a coherent pairing for the mixed theory. |
| [Freyd categories](Categorical/Thms.lean) | Both unfoldings and sequential inclusion preserve arrows. Full native soundness uses central unit, typing coherence and shared tensor comparisons. Full mixed soundness uses the diagrams, central diagonal and fixed native soundness listed above. Primitive purity obligations are vacuous for this signature. |
| [Kleisli specialization](../Categorical/Agreement/Thms.lean) | Pure reindexing at a point determines a monadic product from the ordered product on constant arrows. Its pairing laws follow from the corresponding categorical laws. Evaluation agrees at every packed environment. For closed WHILE, the resulting comparison also proves mixed soundness without separate diagram hypotheses. |

The WHILE expansion `if g then (body; while g do body) else skip` is an
equality of computations and of closed Kleisli arrows. The generated
expansions keep the administrative binders of their respective fixpoint
axioms. No completeness claim identifies semantic equality with derivability.

Build the comparisons and [compiled examples](Translation/Examples/Thms.lean) with

```sh
lake build --wfail +Silmaril.SSA.Isotope.LetParIter.While.Categorical.Thms \
  +Silmaril.SSA.Isotope.LetParIter.While.Examples.Separation.Thms
```

## Finite Brookes behaviors

[The Brookes comparison](Brookes/Thms.lean) uses the existing
[iterator](../../../../Semantics/Brookes/Iteration/Thms.lean) and
[shuffle pairing](../../../../Semantics/Brookes/Parallel/Pairing/Defs.lean)
on `Behavior Store`. Supply the same atom and Boolean guard handlers as
[the Brookes WHILE folds](../../../../Semantics/While/Brookes/Defs.lean).
`encodeGuard` maps only the terminal Boolean to the exit or feedback tag.
Neither handler needs to be atomic, deterministic or total.

`eval_eq_denote` and `evalPar_eq_denotePar` identify the complete saturated
finite behaviors, including open words with gaps that peers can fill.
`lower_eq_denote` and `lowerPar_eq_denotePar` give the same equalities for
the typed compilers under every binder. The loop uses the same union of
finite approximants on both sides, even around a nested fork. Discarding
the shuffle's unit pair keeps every word. `denote_sound` and
`denotePar_sound` transfer closed generated equations to behavior equality.
These results do not characterize infinite executions, blocking or fairness.

Run `lake build --wfail +Silmaril.SSA.Isotope.LetParIter.While.Brookes.Thms`.
