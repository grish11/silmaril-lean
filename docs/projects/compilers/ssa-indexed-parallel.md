# Finite parallel binders in LetParIter

**Neel Krishnaswami** wrote *ssa-v2*. The source of the binary
parallel binder, its sequential image and the conditional equations is
*λ_lab with assertions: threads on separate parts*,
`notes/lab-assertions-par.md` §§1.1–1.4, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. See the
[authorship and third-party notices](../../../NOTICES/KrishnaswamiSSA/README.md).
The indexed extension and proofs here are new Silmaril work. They leave
the pinned calculus unchanged.

Import [`Silmaril.SSA.IndexedParallel.Thms`](../../../Silmaril/SSA/IndexedParallel/Thms.lean).
Names below are in `Silmaril.SSA.IndexedParallel`.
The target is [native LetParIter](../logic/letpariter.md) and its
[exact equation institution](../logic/letpariter-institution.md).

## Using the binder

Choose an ordered family `X : Fin k → τ`. Supply `e i : Expr P Γ β (X i)`
for each field and a continuation `b : Expr P Γ (scope β X).2 B`.
The branches all see the original contexts. Only the continuation sees
the new slots. For named fields choose an enumeration `Fin k ≃ I` and
pull back the result types and expressions along it.

| Arity | `gather X e` | `letPar X e b` |
| --- | --- | --- |
| 0 | Unit | The original body |
| 1 | The unique branch | Native `let₁` |
| 2 | Native `par` | Native `let₂` on that fork |
| 3 or more | Right-nested `par` with no final unit | Destructure the head and packed tail, then unpack the tail |

`scope_length` counts the old and new slots. Field 0 is introduced
first. The last field is bound variable 0. `unpack` destructures a
value already computed. Its typed renaming skips the packed slot under
two fresh binders. It never runs a branch twice.
[`map_gather`, `map_unpack`, `map_letPar`](../../../Silmaril/SSA/IndexedParallel/Equations.lean)
commute with instruction relabelling on exact typing derivations.

## Equations and evaluation

`Related z` is native `LetParIter.Equiv z` on the stored derivations.
`gather_congr`, `unpack_congr` and `letPar_congr` lift this judgment.
`gather_swap` exchanges the first branch with the remaining block.
`gather_assoc` flattens the first two fields of a left-nested fork.
Both use native tuple programs to move the result coordinates.
`gather_unit_left` and `gather_unit_right` project away a pure unit.
`gather_serial` equates the fork to left-to-right `pair` when **every**
branch is syntactically pure at `z`. For model soundness take `z = ⊥`.

[Value equivalences](../../../Silmaril/SSA/IndexedParallel/Values.lean)
use the fixed native type model. `fields` decodes the result into a
dependent function. `slots` extends an environment by that function.
Their composition `frame` has an inverse recovering the original
environment and packed value. `fields_permute` specifies each coordinate
of a transported result.

[Evaluation theorems](../../../Silmaril/SSA/IndexedParallel/Semantics.lean)
identify `gather` after decoding with `fork`, which computes a flat tuple
using the chosen symmetric parallel pairing. `eval_letPar_flat` and
`evalShared_letPar` bind this computation once to the extended
environment. `eval_packed` compares the binder with a single `let₁`
followed by `unpack`. `sat_unpack_iff` reflects as well as preserves
equations of continuations because every flat environment is covered.
`eval_letPar_reduct` and `eval_letPar_hom` give the signature and strict
model morphism laws.

## Two ways to present signatures

[`Term`](../../../Silmaril/SSA/IndexedParallel/Syntax.lean) is an
intrinsically typed syntax. It retains all the native sequential,
case and iteration constructors. `par` forms the packed parallel
result. `bindPar` uses the flat continuation scope. At any depth a
parallel node can use a spelling from the selected profile.

| Profile | Parallel node spellings |
| --- | --- |
| `binary` | Empty and binary |
| `unaryBinary` | Empty, unary and binary |
| `indexed` | Indexed at every arity |
| `mixed` | Empty and binary alongside arbitrary indexed nodes |

[`Term.expand_quote`](../../../Silmaril/SSA/IndexedParallel/Expansion.lean)
recovers each exact native derivation. `Term.expand_map` and
`Term.quote_map` commute with typed opcode relabelling, including
propositional transports of instruction source and target types.
`Term.indexed_not_injective` exhibits the obstruction to a raw inverse.
A unary fork of unit and unit itself are distinct nodes.
`Term.split` therefore takes the kernel quotient of *exact expansion*.
`Term.class_roundTrip` recovers the original class. This quotient
retains the distinction between different derivations and between
syntactically different endpoints of a generated equation.

1. For any fixed native type system and effect set,
   [`sentences`](../../../Silmaril/SSA/IndexedParallel/Institution.lean)
   gives a bijection at each signature with the original LetParIter
   equation sentences. `map_equate` identifies the institution's
   action with structural relabelling on both representatives.
   `toNative` is a natural isomorphism into the existing
   `LetParIter.Institution.inst`. `coInsIso` packages both directions
   over the identity signature functor. `compare` and `compare_trans`
   compare any profiles coherently. All models and strict arrows are
   retained. `reduct` identifies the full model functor of each
   signature arrow.
2. For simple types `Ty α`,
   [`Profiles.presented`](../../../Silmaril/SSA/IndexedParallel/Profiles.lean)
   takes the existing `IndexedLambdaSSA.Signatures.equivalence p α ε`
   as an argument. This allows nested products **and** coproducts
   in the [indexed signature category](../../../Silmaril/SSA/IndexedLambdaSSA/Institution/Signatures.lean).
   Arrows preserve expanded endpoints and exact effects.
   `Profiles.forward` and `Profiles.backward` compare institutions
   along the signature equivalence. `Profiles.roundTrip` and
   `Profiles.nativeRoundTrip` identify the composite corridors with
   transport along the unit and inverse counit. `Profiles.between`
   changes both profiles. Term judgments are at normalized types.

The following client compares signatures and programs together.

```lean
module

import Silmaril.SSA.IndexedParallel.Thms
import Silmaril.SSA.IndexedLambdaSSA.Institution.Signatures

/-! # Simple-type signatures and indexed parallel syntax together -/

namespace Silmaril.SSA.IndexedParallel

open CategoryTheory Silmaril.Isotope
open LetIter.ProofRelevant.Semantics
open IndexedProducts (Profile)
open IndexedLambdaSSA.Signatures (Sign equivalence reindex)

universe u v w
variable (ν : Type w) [DecidableEq ν] (p q : Profile)
  {α ε : Type u} [Subtyping (Ty α)] [TypeModel.{u, v} (Ty α)] [Bot ε]

example :
    reindex p (institution ν p) ≅
      ((equivalence p α ε).trans (equivalence q α ε).symm).functor ⋙
        reindex q (institution ν q) :=
  Profiles.between ν p (equivalence p α ε) q (equivalence q α ε)

end Silmaril.SSA.IndexedParallel
```

## Translation validation

The [direct evaluator](../../../Silmaril/SSA/IndexedParallel/Eval.lean)
recurses on the indexed tree. In particular a flat binder consumes
the returned tuple without going through native destructuring.
`Term.eval_expand` equates this interpreter with native evaluation.
`Term.eval_hom` and `Term.eval_reduct` cover changes of models and
signatures. `sat_equate` computes institution truth by direct evaluation
at **all** free and bound environments. `validate` accepts a native
generated equation at bottom purity as a certificate for a candidate.
There is no decision procedure for arbitrary program equivalence here.

The [read-only regression](../../../Silmaril/Proofs/SSA/IndexedParallel/Regression.lean)
joins two reads around a unit field. Selecting the wrong numeric slot
changes the answer from 3 to 9. `wrong_slot` refutes the indexed
sentence, `wrong_native` excludes a generated native equation, and
`translated_wrong_slot` refutes the sentence after tagging primitive
instructions. `canonical` validates the quoted expansion.
`blocked` checks that ignoring a result does not skip its effect.

## Scope

A model fixes the value interpretation and supplies a lawful monad,
lawful Elgot iteration, symmetric parallel pairing and primitive
interpretations. These results concern independent computations with
ordered results. They do not identify parallel with arbitrary effectful
sequencing or license interchanging two effectful continuations.
Krishnaswami's refined regions, frame and locality premises, ghost
operations, scheduler traces and locks require separate comparisons.

```sh
lake build --wfail +Silmaril.SSA.IndexedParallel.Thms
make check CHECK_TARGETS='+Silmaril.SSA.IndexedParallel.Thms +Silmaril.Proofs.SSA.IndexedParallel.Regression'
```
