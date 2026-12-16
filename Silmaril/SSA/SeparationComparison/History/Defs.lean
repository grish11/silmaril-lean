module

public import Silmaril.SSA.Krishnaswami.Model.RARefine.Thms

/-! # One shared atomic location

New invariants for Neel Krishnaswami's original `raW` in *ssa-v2*,
parallel §§9.4(e), 11.5. See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section
namespace SSA.SeparationComparison.History
open Nom RA

variable {A V : Type} [DecidableEq A] [Nominal A V]

/-- Every message carries a permitted value and publishes its own timestamp.
No other view coordinate is constrained here. -/
def Messages (x : A) (P : V → Prop) (H : Hist A V) : Prop :=
  ∀ t v U, H.msg t = some (v, U) → P v ∧ U.ts x = t

/-- The shared part contains the entire history at x. Other cells are permitted. -/
def Shared (x : A) (P : V → Prop) : Set (WStore A V) :=
  {s | ∃ H, s.1.val x = some (.hist H) ∧ Messages x P H}

/-- The private view stays at the same key, never retreats at any location,
and meets an action-specific condition on the return and new view. -/
def Post {B : Type} (τ : A) (U : View A) (R : B → View A → Prop) : Set (B × WStore A V) :=
  {p | ∃ U', p.2.1.val τ = some (.view U') ∧ (∀ y, U.ts y ≤ U'.ts y) ∧ R p.1 U'}

end SSA.SeparationComparison.History
