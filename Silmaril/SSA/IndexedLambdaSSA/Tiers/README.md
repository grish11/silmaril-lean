# Finite arities in LetSeq and LetCase

The λSSA family follows **Jad Ghalayini and Neel Krishnaswami**,
[*The Denotational Semantics of SSA*](https://arxiv.org/abs/2411.09347v2),
and [Ghalayini's thesis](../../../../NOTICES/imbrem-thesis/README.md).
**Neel Krishnaswami** wrote *ssa-v2*, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. See the
[public notice](../../../../NOTICES/KrishnaswamiSSA/README.md) and
`notes/lambda-iter-and-eec.md` for the related intrinsic calculus.
The constructions and proofs here extend the existing Isotope institutions.
They change no rule or proof in the port.

Import `Silmaril.SSA.IndexedLambdaSSA.Tiers.Thms`. Names below are relative
to `Silmaril.SSA.IndexedLambdaSSA.Tiers`.

## Write and check a term

[Seq.Term and Case.Term](Defs.lean) restrict the
[existing indexed syntax](../Defs.lean) before expansion. Both allow named free
variables, scoped bound variables, instructions, let, tuples, projections and
binary destructuring. Case adds injections and switches. Neither allows a
loop. Seq excludes even a one-way injection whose expansion would leave no
trace of the sum.

Products and sums nest to the right. At arity zero the tuple is unit,
there is no tag, and a switch aborts. At arity one a switch still binds
its scrutinee exactly once. Longer switches keep the payload at slot zero
and shift references to outer variables past the intermediate sum.
[Checks](Checks.lean) exercises those cases, both spellings of a pair,
a fourth-field projection, and an opcode map identifying two symbols.

For either tier, use `select a d` with a native derivation `d` of
`a.lower`. Checking is extrinsic at the expanded type. The chosen
derivation can record intermediate types missing from the bare term.
`lower_quote` recovers any binary term and `embed_lower` identifies the
result in LetIter. [Selected.class_eq_iff](Selected.lean) identifies
spellings exactly when their native **term and derivation** agree.
The quotient adds no program equations. The inverse quotes the term
and preserves the original derivation.

## Choose a model

Use [Seq](Seq.lean) with product and unit type formers alone.
[Case](Case.lean) also needs coproducts and the empty type.
Both fix a free context and allow arbitrary common bound contexts and
result types in equations.

| API in either namespace | Model category and satisfaction |
| --- | --- |
| `algebraIso`, `sat_algebra` | All native operation algebras and homomorphisms. Compare the structural folds of the two derivations. |
| `relationalIso`, `sat_relational` | A fixed value interpretation and arbitrary primitive relations, with inclusions as arrows. Compare successful outcomes in every free and bound environment. |

Instruction maps preserve the two endpoint types and the effect.
`algebra_map` and `relational_map` identify the sentence action with
structural relabelling and translation of each selected derivation.
`algebra_reduct` and `relational_reduct` identify the entire backwards
functors, including their actions on arrows. These are isomorphisms of
room functors over the native instruction signatures.

[compare and compareRel](Thms.lean) also vary the primitive endpoint
spellings over fixed base sorts, using maps checked on expanded profiles.
Choose `.mixed`, `.indexed`, `.unaryBinary` or `.binary`.
The [inclusions](Transport.lean) from Seq to Case and from Case to exact
LetIter are natural transformations. To retain a *particular* Case
spelling in the LetIter interface, supply its surface typing proof.
On classes, the inclusion works without that extra input. The relational
test makes no assertion about traces, divergence or faults.

## Check

```sh
lake build --wfail +Silmaril.SSA.IndexedLambdaSSA.Tiers.Checks
lake env leanchecker --fresh Silmaril.SSA.IndexedLambdaSSA.Tiers.Checks
```
