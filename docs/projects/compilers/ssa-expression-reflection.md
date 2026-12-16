# Standalone lexical expressions

**Neel Krishnaswami**, *λ_SSA, ordinary SSA, and the label calculus*,
`notes/ssa.md` §§2.1, 2.7 and §5 point 3, *ssa-v2* at
`80df7eaef18731316a51ccf036a32b6eb662b033` ([notice][notice]).
The [region converse](ssa-lexical-reflection.md) gives region proofs even
when its inputs are expressions. The standalone question asks for a proof
entirely in Figures 14–16 of **Jad Ghalayini and Neel Krishnaswami**,
[*The Denotational Semantics of SSA*, v2](https://arxiv.org/abs/2411.09347v2),
at the original fragment bound.

## Separating interpretations

The following new results are in [`SSA.ExpressionReflection`][api].

* [`possible_iff_separate`][consistency] characterizes when λ_iter
  distinguishes the two injections of unit. They coincide exactly
  when the input context admits a pure term of empty type. In this
  case `LexEquations.ExprEq.initial_of_pure` already equates every
  pair admitted by the chosen expression fragment.
* [`exists_support`][support] extends a possible context to a maximal
  consistent collection of types. If neither summand can be added,
  each gives a pure contradiction using finitely many assumptions.
  Case analysis then refutes the sum. This gives the disjunction law
  for inhabitation even for infinite signatures.
* [`realize`][model] extends any functional collection of recorded
  pure calls on constructor values to a total interpretation. Atomic
  variables get distinct names. An unrecorded input has an available
  output by the pure instruction's typing. Effectful calls instead
  produce action nodes carrying the symbol and argument, with a
  continuation for every reply, including the case of no replies.
* [`focus`][focus] puts any loop-free computation in evaluation
  order at its original bound. Instructions have variable operands.
  The continuation of a sum test is distributed into both branches.

## Testing open expressions

[`constructor_tests`][inputs] reduces equality at *any* of the three
fragment bounds to testing all constructor substitutions. Unlike closing
the terms, this permits fresh variables at atomic leaves. It works for
arbitrary base types and instructions.

An [observer][observer] is a predicate on computations of one answer
type, invariant under derivable equations. Two pure values agree for
the observer if replacing one by the other in **any** continuation at
that bound preserves the predicate. This relation records information
local to a path. It adds no equation to the expression theory.

* [`select_data`][select] keeps a distinction while assigning a
  constructor value to a pure expression. Product projections suffice
  for pairs. Sum η ensures at least one branch preserves the distinction.
  A new atomic name can be introduced by binding the value.
* [`select_inputs`][inputs] applies this construction to the whole
  context. `agrees_subst` turns pointwise agreement into simultaneous
  replacement.
* [`answer` and `reply`][calls] handle repeated pure calls and
  matching effectful calls respectively. Every model of the extended
  table realizes the old entries by `restrict_names`.

These results alone leave the standalone converse open for arbitrary
expressions. It remains to show that any two inequivalent focused terms
are distinguished by some action-tree interpretation.

## Public client

```lean
import Silmaril.SSA.ExpressionReflection.Thms
open SSA SSA.ExpressionReflection

example {S : Sig} (Γ : Ctx S) (h : Possible Γ) :
    ¬ Eqv (.inl .unit : Tm S .imp Γ (.sum .unit .unit)) (.inr .unit) :=
  (possible_iff_separate Γ).mp h

open LexEquations
example {S : Sig} {Γ : Ctx S} {A : S.Ty} {a b : Tm S .imp Γ A}
    (ha : Fragment.paper.fits a) (hb : Fragment.paper.fits b)
    (h : ∀ (Δ : Ctx S) (i : Inputs Γ Δ), ExprEq .paper (a.subst i.val) (b.subst i.val)) :
    ExprEq .paper a b :=
  (constructor_tests ha hb).mpr h
```

[Examples][examples] use a pure instruction whose target is empty.
The context with an operand is impossible, but the empty context is
possible. An effectful instruction returning that operand type can
still be interpreted.

```bash
lake build --wfail +Silmaril.SSA.ExpressionReflection.Examples
find Silmaril/{,Proofs/}SSA/ExpressionReflection -name '*.lean' |
  sed 's/\.lean$//;s|/|.|g' |
  lake env xargs -I@ env SILMARIL_REPLAY_MODULE=@ lean tools/compiler-explorer/Replay.lean
```

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../Silmaril/SSA/ExpressionReflection/Thms.lean
[consistency]: ../../../Silmaril/SSA/ExpressionReflection/Consistency/Thms.lean
[support]: ../../../Silmaril/SSA/ExpressionReflection/Inhabitation/Thms.lean
[model]: ../../../Silmaril/SSA/ExpressionReflection/Model/Thms.lean
[focus]: ../../../Silmaril/SSA/ExpressionReflection/Focus/Thms.lean
[examples]: ../../../Silmaril/SSA/ExpressionReflection/Examples.lean
[inputs]: ../../../Silmaril/SSA/ExpressionReflection/Inputs/Thms.lean
[observer]: ../../../Silmaril/SSA/ExpressionReflection/Observation/Defs.lean
[select]: ../../../Silmaril/SSA/ExpressionReflection/Selection/Thms.lean
[calls]: ../../../Silmaril/SSA/ExpressionReflection/Calls/Thms.lean
