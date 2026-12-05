module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Defs
public import Silmaril.SSA.Isotope.LetCase.Ordered.Defs

/-! # Typed pure constants beside a preorder on effectful primitives

`CSig C cty K P src trg` has two kinds of generators:
- **typed pure constants** `const c : unit → cty c`, one atom sort `cty c` for
  each `c : C`. They are the only primitives passing the purity test `false`;
- **effectful primitives** `prim k p : src k → trg k`, one fibre `P k` for each
  key `k`. Each fibre carries a `Preorder`, as in `Ordered.Preorder.PSig`.

`constTheory` has the axioms `op (prim k p) t ⊑ op (prim k q) t` for `p ≤ q`.
No equation mentions a constant.

The separator `ocodeModel` extends the code model of `PureAtom`:
- a constant answers at once, deterministically, with its own code
  `Code.app (const c) Code.unit`. Two different constants have different codes,
  and no constant code is an input code;
- an effectful primitive answers with the own-labelled pending tags and
  exchanges of every primitive below it at the same operand, as in
  `Ordered.Preorder.preModel`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreConst

open LocallyNameless (Derivation Tm TypedRelation)
open Reply (Γ₀)
open Silmaril.Semantics.NondeterministicTrace (Tagged)

/-- Typed pure constants `const c : unit → cty c` and effectful primitives
`prim k p : src k → trg k`. -/
inductive CSig (C : Type) {α : Type} (cty : C → α) (K : Type) (P : K → Type)
    (src trg : K → Ty α) : Type where
  | const (c : C)
  | prim (k : K) (p : P k)

variable {C : Type} {α : Type} {cty : C → α} {K : Type} {P : K → Type} {src trg : K → Ty α}

instance : HasTy (CSig C cty K P src trg) (Ty α) where
  src
    | .const _ => .unit
    | .prim k _ => src k
  trg
    | .const c => .base (cty c)
    | .prim k _ => trg k

/-- Only the constants pass the purity test `false`. -/
instance : HasEff (CSig C cty K P src trg) Bool where
  eff
    | .const _ => false
    | .prim _ _ => true

variable [∀ k, Preorder (P k)]

/-- The primitive axioms `op (prim k p) t ⊑ op (prim k q) t` for `p ≤ q`. -/
def constTheory : TypedRelation Empty (CSig C cty K P src trg) (Ty α) :=
  fun {n} _ a b _ => ∃ (k : K) (p q : P k) (t : Tm Empty (CSig C cty K P src trg) n), p ≤ q ∧
    a = .op (.prim k p) t ∧ b = .op (.prim k q) t

/-- Constants answer with their own code; a primitive answers with the
own-labelled pending traces of every primitive below it. -/
def ocodeModel : Isotope.Semantics.InstructionModel (CVal α (CSig C cty K P src trg))
    (CSig C cty K P src trg) (CObs α (CSig C cty K P src trg)) where
  eval
    | .const c, x => pure (show Code (CSig C cty K P src trg) from Code.app (.const c) (encode x))
    | .prim k q, x => Tagged.ofOutcomes (⋃ (p : P k) (_ : p ≤ q),
        Tagged.outcomes (pending (α := α) (.prim k p : CSig C cty K P src trg) x))

/-- Run an exact derivation in the ordered code model. -/
def ocrun {n : Nat} {β : BoundCtx (Ty α) n} {t : Tm Empty (CSig C cty K P src trg) n} {A : Ty α}
    (d : Derivation (CSig C cty K P src trg) Γ₀ β t A)
    (ρ : Isotope.Semantics.BoundEnv (CVal α (CSig C cty K P src trg)) β) :
    CObs α (CSig C cty K P src trg) (CVal α (CSig C cty K P src trg) A) :=
  d.denote (CVal α (CSig C cty K P src trg)) ocodeModel (fun x => x.elim) ρ

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreConst
