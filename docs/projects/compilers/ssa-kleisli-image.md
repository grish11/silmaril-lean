# Which Freyd models are Kleisli models?

**Neel Krishnaswami** defined the indexed Freyd categories, iteration,
interpretations and monad comparison in *ssa-v2*, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. See the
[attribution and permission notice](../../../NOTICES/KrishnaswamiSSA/README.md)
for the original development and third-party provenance. The representation
theorem, model transport and counterexample here are new Silmaril proofs.
They make no changes to the port.

Fix a cartesian monoidal value category `V` with Krishnaswami's
`SSA.Distributive` structure. In the
[calculus institutions](ssa-equations.md) a categorical model chooses
an indexed Elgot Freyd background `K` and interprets the signature.
A monadic model chooses a strong Elgot monad on the same `V`. The
[model inclusion](../../../Silmaril/SSA/CalculusInstitution/ModelReduct.lean)
takes its induced Kleisli background. The arrows of both model
groupoids are iteration-preserving isomorphisms of indexed effects
carrying the primitive assignment exactly.

**The inclusion is fully faithful. Its essential image consists precisely
of the models for which every result type has a generic computation.**
The result types here range over all objects of `V`, including those
outside the vocabulary of the signature.

## Criterion and construction

Import [KleisliImageModels](../../../Silmaril/SSA/CalculusInstitution/KleisliImageModels.lean).
Names below are relative to
`Silmaril.SSA.CalculusInstitution.Freyd.KleisliImage`.

For each result `A`, [computations](../../../Silmaril/SSA/CalculusInstitution/KleisliImageDefs.lean)
is the presheaf `Γ ↦ K.Hom Γ A`, acting on pure context maps by
substitution. `Representable K` means that each of these presheaves
is representable in Mathlib's sense. A `Representation K` chooses
objects `T A` and bijections

```text
V(Γ, T A) ≃ K.Hom Γ A
```

natural in `Γ`. Equivalently, every computation of type `A` is the
substitution of a unique pure map into a fixed generic computation
of that type. There are no further coherence hypotheses on the
choices for different result types.

* `Representation.generic` decodes the identity. `generic_reidx`
  reconstructs any computation. `encode_reidx`, `encode_after` and
  `encode_comp` give context naturality, result naturality and
  Kleisli composition. `triple` uses Silmaril's
  [Kleisli triples](../../../Silmaril/Semantics/Calco2019/KleisliTriple.lean).
* [strong_iff](../../../Silmaril/SSA/CalculusInstitution/KleisliImageStrength.lean)
  applies even without iteration. `Representation.strong` obtains
  strength by applying the Freyd action to the generic computation.
  `equiv` is the indexed equivalence with the original representing
  bijections. It preserves bind, pure maps and case.
* [elgot_iff](../../../Silmaril/SSA/CalculusInstitution/KleisliImageElgot.lean)
  adds the given indexed iterator. `Representation.elgot` transports
  ordinary dagger and `encode_iter` recovers the original feedback
  on **open** loop bodies.
* `realize` carries an entire interpretation across the comparison.
  `realize_restrict` commutes with signature change. `essImage_iff`
  uses Mathlib's essential image of `embed V S`, the component of
  the existing Kleisli comorphism. `essImage_restrict` both preserves
  and reflects membership.

This uses Krishnaswami's `notes/proofs.md` §§1.1–1.9 and
`lean/SSA/Cat/{IndexedToFreyd,FreydEquiv,MonadFreyd}.lean`.
The strength calculation generalizes the one for the two EEC†
fragments in [StrongIndexed](../../../Silmaril/SSA/StrongIndexed/README.md).
StrongIndexed also treats the converse problem of realizing a given monad
by a two-sided EEC† category. The criterion here starts with an arbitrary
Freyd background. It needs neither an EEC† presentation nor closure
of the value category. The background comparison allows a computation
universe different from that of pure maps. The institution inclusion
itself uses the same hom universe on both sides.

## Reconstructing a whole model groupoid

[KleisliImageEquivalence](../../../Silmaril/SSA/CalculusInstitution/KleisliImageEquivalence.lean)
uses the subtype `Background V` of representable indexed Elgot Freyd
backgrounds. A model in `Image V S` has a proof of membership and
the same interpretation as its underlying categorical model.
`ofEssImage` lifts a witness of membership from the original groupoid.

```text
Monadic V S   ──toImage──▶   Image V S   ──includeImage──▶   Categorical V S
               ◀────────
               reconstruct
```

Both forward functors are fully faithful. Their composite is exactly
`embed V S` by `factor`. The left pair forms `equivalence V S`.
Reconstruction chooses representatives once per background, independently
of the vocabulary. On a computation, `reconstruct_map` first decodes,
then applies the given isomorphism, then encodes in the target.

`reconstruction` is natural in the signature. `reconstruct_reduct`
is an equality of functors, including their maps on arrows.
`unit_restrict` and `counit_restrict` identify the structural arrows of
the equivalence across that equality. Reconstruction is noncomputable.
The equivalence supplies natural isomorphisms for the two round trips.
It does not assert literal equality between chosen monads.

## Equations and mixed syntax

[KleisliImageSatisfaction](../../../Silmaril/SSA/CalculusInstitution/KleisliImageSatisfaction.lean)
builds institution comorphisms in both directions, `toMonadic` and
`fromMonadic`. They keep every signature, local link and equation.
The reverse direction needs isomorphism invariance of equality on native
equations. This follows from Krishnaswami's `lean/SSA/Model/Transport.lean`
for the following tests.

| Equation test | Invariance proof |
| --- | --- |
| Pure value equality before the effect embedding | `pure_invariant` |
| Computation equality, either grade, with feedback at impure grade | `iter_invariant` |
| Label terms | `lab_invariant` |
| Lexical, strict and A-normal regions | `lexical_invariant`, `strict_invariant`, `anf_invariant` |
| Ordinary SSA programs with dominance evidence | `program_invariant` |

`Invariant.inherited` extends the test to any typed lowering.
`sat_realize` works with any supplied representation and linked
sentence. `monadic_entails_iff` says that consequence from any set of
premises in all strong Elgot monad models is exactly consequence in
the representable categorical models.

[KleisliImageIndexed](../../../Silmaril/SSA/CalculusInstitution/KleisliImageIndexed.lean)
applies the same construction to the existing ordered profiles in
`SSA.Indexed`. Supply a term presentation such as `expressions d ε`,
`controls d`, `trees d` or `programs d` and the matching invariance
proof. Classes identify terms with identical binary expansion.
`Indexed.sat_map` compares reconstruction after equation translation
with testing the original equation in the reduct. `Indexed.entails_iff`
keeps arbitrary premises. These statements apply to each dialect.

The [worked example](../../../Silmaril/SSA/CalculusInstitution/KleisliImageExamples.lean)
combines a binary pure operation with a unary result and two nullary
effects returning ordered triples. Their first and last bits differ.
A unary wrapper disappears in expansion. The triple associates to the
right without padding. Identifying the two effect names makes their
equation true in every reconstructed model. `Examples.no_expansion`
rules out obtaining the distinguishing model by this signature reduct
even up to isomorphism. This obstruction is independent of the
nonrepresentable backgrounds below.

## A counterexample over Set

Import [KleisliImageLimit](../../../Silmaril/SSA/CalculusInstitution/KleisliImageLimit.lean).
[sequences](../../../Silmaril/SSA/CalculusInstitution/KleisliImageSequences.lean)
forms eventually constant sequences of whole computations. All
operations, including iteration, act pointwise. A single bound must
work for the entire input context. If two computations differ, a
sequence can change at any prescribed coordinate. A generic
computation would impose its own bound on **every** substitution.
`unrepresented` proves the contradiction.

Use the empty and total relations on a singleton in Krishnaswami's
relational model. `rel_unrepresented` rules out even a representing
object for a singleton result. Given any Set interpretation, `countermodel`
keeps the pure primitives and assigns the constant empty relation to
each effectful primitive. Thus `set_essSurj_iff` says that over Set
the comparison is essentially surjective **only if the categorical
model groupoid is empty**, and that condition suffices.

`Examples.failure_not_surjective` covers the empty signature and any
number of effectful instructions with profile `1 → 0`. A pure
instruction with that profile makes the groupoid empty by
`Examples.impossible_pure`. Failure of essential surjectivity concerns
backgrounds. It does not by itself separate the equational theories.

## Checks

```sh
make check CHECK_TARGETS="+Silmaril.SSA.CalculusInstitution.KleisliImageExamples"
lake env leanchecker --fresh Silmaril.SSA.CalculusInstitution.KleisliImageExamples
```
