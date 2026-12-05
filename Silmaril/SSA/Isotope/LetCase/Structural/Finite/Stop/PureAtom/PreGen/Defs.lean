module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Defs
public import Silmaril.SSA.Isotope.LetCase.Ordered.Defs

/-! # Pure generators with atom results beside a preorder on effectful primitives

`GSig G gsrc gty K P src trg` has two kinds of generators:
- **pure generators** `gen g : gsrc g → gty g`. The argument type `gsrc g` is
  arbitrary: unit, atoms, sums, products and the empty type. The result is
  always the atom sort `gty g`. These are the only primitives passing the
  purity test `false`;
- **effectful primitives** `prim k p : src k → trg k`, one fibre `P k` for each
  key `k`. Each fibre carries a `Preorder`, as in `Ordered.Preorder.PSig`.

`genTheory` has the axioms `op (prim k p) t ⊑ op (prim k q) t` for `p ≤ q`.
No axiom mentions a pure generator.

The separator `ocodeModel` extends the code model of `PureAtom`:
- a pure generator is a function. On an argument value `x` it answers at once,
  deterministically, with the application code `Code.app (gen g) (encode x)`
  built on the exact typed code of `x`. Codes of nested applications are
  nested trees, and different generators or different arguments give
  different codes;
- an effectful primitive answers with the own-labelled pending tags and
  exchanges of every primitive below it at the same operand, as in
  `Ordered.Preorder.preModel`.

Typed constants (`PreConst`) are the pure generators with unit arguments.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreGen

open LocallyNameless (Derivation Tm TypedRelation)
open Reply (Γ₀)
open Silmaril.Semantics.NondeterministicTrace (Tagged)

/-- Pure generators `gen g : gsrc g → gty g` and effectful primitives
`prim k p : src k → trg k`. -/
inductive GSig (G : Type) {α : Type} (gsrc : G → Ty α) (gty : G → α) (K : Type) (P : K → Type)
    (src trg : K → Ty α) : Type where
  | gen (g : G)
  | prim (k : K) (p : P k)

variable {G : Type} {α : Type} {gsrc : G → Ty α} {gty : G → α} {K : Type} {P : K → Type}
  {src trg : K → Ty α}

instance : HasTy (GSig G gsrc gty K P src trg) (Ty α) where
  src
    | .gen g => gsrc g
    | .prim k _ => src k
  trg
    | .gen g => .base (gty g)
    | .prim k _ => trg k

/-- Only the pure generators pass the purity test `false`. -/
instance : HasEff (GSig G gsrc gty K P src trg) Bool where
  eff
    | .gen _ => false
    | .prim _ _ => true

variable [∀ k, Preorder (P k)]

/-- The primitive axioms `op (prim k p) t ⊑ op (prim k q) t` for `p ≤ q`. -/
def genTheory : TypedRelation Empty (GSig G gsrc gty K P src trg) (Ty α) :=
  fun {n} _ a b _ => ∃ (k : K) (p q : P k) (t : Tm Empty (GSig G gsrc gty K P src trg) n),
    p ≤ q ∧ a = .op (.prim k p) t ∧ b = .op (.prim k q) t

/-- A pure generator builds its application code on the argument's code; a
primitive answers with the own-labelled pending traces of every primitive below
it. -/
def ocodeModel : Isotope.Semantics.InstructionModel (CVal α (GSig G gsrc gty K P src trg))
    (GSig G gsrc gty K P src trg) (CObs α (GSig G gsrc gty K P src trg)) where
  eval
    | .gen g, x =>
      pure (show Code (GSig G gsrc gty K P src trg) from Code.app (.gen g) (encode x))
    | .prim k q, x => Tagged.ofOutcomes (⋃ (p : P k) (_ : p ≤ q),
        Tagged.outcomes (pending (α := α) (.prim k p : GSig G gsrc gty K P src trg) x))

/-- Run an exact derivation in the ordered code model. -/
def ocrun {n : Nat} {β : BoundCtx (Ty α) n} {t : Tm Empty (GSig G gsrc gty K P src trg) n}
    {A : Ty α} (d : Derivation (GSig G gsrc gty K P src trg) Γ₀ β t A)
    (ρ : Isotope.Semantics.BoundEnv (CVal α (GSig G gsrc gty K P src trg)) β) :
    CObs α (GSig G gsrc gty K P src trg) (CVal α (GSig G gsrc gty K P src trg) A) :=
  d.denote (CVal α (GSig G gsrc gty K P src trg)) ocodeModel (fun x => x.elim) ρ

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreGen
