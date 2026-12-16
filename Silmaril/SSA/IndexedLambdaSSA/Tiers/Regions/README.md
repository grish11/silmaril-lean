# Selected typing derivations for nested λSSA regions

**Jad Ghalayini and Neel Krishnaswami** developed the calculus in
[*The Denotational Semantics of SSA*](https://arxiv.org/abs/2411.09347v2).
See also [Ghalayini's thesis](../../../../../NOTICES/imbrem-thesis/README.md)
and the [public notice](../../../../../NOTICES/KrishnaswamiSSA/README.md) for
**Neel Krishnaswami's** *ssa-v2* (revision
`80df7eaef18731316a51ccf036a32b6eb662b033`, `notes/ssa.md`).
This is a new Silmaril extension of the Isotope nested λSSA calculus.
It leaves Krishnaswami's port and the existing extrinsic institutions unchanged.

Import `Silmaril.SSA.IndexedLambdaSSA.Tiers.Regions.Thms`.
Names below are relative to `Silmaril.SSA.IndexedLambdaSSA.Tiers.Regions`.

## What expansion preserves

[Binary](Defs.lean) pairs an actual Isotope region with a data-valued
`LambdaSSA.Region.Derivation`. This includes each operand's exact LetCase
derivation, the binder types and the parameter types of every internal
block. The input context and ordered family of exits form the common
index of an equation.

Use [select](Equations.lean) with an independently typed surface region
and a derivation of its binary expansion. `exists_selection` covers every
typed spelling. This is an existence result and does not infer intermediate
types. In the other direction, `(split p P i).quote` retains the specified
derivation and quotes the raw code. `equations` is a bijection on pairs
of expansion classes. By [Selected.class_eq_iff](../Selected.lean) two
spellings are in the same class exactly when their **code and witness**
agree. The syntax, typing and binary expansion of the surface language
are the [existing ones](../../Defs.lean).

[Binary.map_id, map_comp and map_code](Relabel.lean) identify the action
of a typed, effect-preserving opcode map on the entire witness and its
erasure. The laws allow non-injective maps. They hold for arbitrary nesting
and numbers of local labels and exits, including zero.

## Which equations hold

Each comparison is an isomorphism of room functors over `InstrSig τ ε`
for small type and effect codes with `TypeFormers τ`. Each retains the
whole model category and the backwards functor on objects and arrows.

| Isomorphism | Models and satisfaction |
| --- | --- |
| [coherentIso](Coherent.lean) | The existing discrete category of coherent region models of a fixed strong Elgot Freyd functor with central unit. Compare native denotations for equality. |
| [orderedIso](Coherent.lean) | Discrete coherent models with a chosen lawful hom preorder. Test the directed inequality in that order. No additional central-unit hypothesis. |
| [Structural.iso](Structural.lean) | All small LetCase operation algebras at the empty free context, with their homomorphisms. Interpret operands and compare the resulting typed control trees. |

For the first two, `forgetCoherent` and `forgetOrdered` naturally map
selected sentences into the existing extrinsic presentations.
`sat_coherent` and `sat_ordered` give the exact satisfaction conditions.
`Sentence.forget_surjective` proves coverage. Erasure can lose information.

The structural test retains the written control flow. It does **not**
execute a CFG. `Structural.observe_reduct` transports observations along
opcode maps, and `observe_hom` along algebra homomorphisms. In the
initial algebra, `read_observe` recovers the entire witness. Thus
`valid_iff` characterizes validity in **all structural models** by equality
of expansion classes. It makes no such claim for categorical validity.

[DeadBlock](Separation.lean) gives a reason to keep these tests separate.
The entry and an unused internal block both jump to an external unit exit.
Changing the block parameter type leaves even the surface syntax unchanged.
Every coherent model equates the two sides by `sat_coherent_of_code`.
In the initial structural model, `DeadBlock.sat_initial_iff` holds exactly
when the parameter types agree.

[coherentCompare, orderedCompare and Structural.compare](Thms.lean)
also vary the spelling of primitive input and output types over free codes
`Ty α`. These use the [signature equivalence](../../Institution/Signatures.lean)
for binary, unary/binary, indexed and mixed profiles. The comparison fixes
the base sorts and effects and checks primitive endpoints after expansion.

## Examples and verification

[Checks](Checks.lean) selects derivations of a nullary switch with no
external exits, a unary switch that evaluates its scrutinee once, a mixed
pair of calls, and a three-way switch with an outer variable. It also
identifies two opcodes and separates two dead-block typings.

```sh
lake build --wfail +Silmaril.SSA.IndexedLambdaSSA.Tiers.Regions.Checks
lake env leanchecker --fresh Silmaril.SSA.IndexedLambdaSSA.Tiers.Regions.Checks
```
