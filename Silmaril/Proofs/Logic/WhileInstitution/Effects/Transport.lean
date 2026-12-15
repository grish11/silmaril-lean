module

public import Silmaril.Logic.WhileInstitution.Effects.Defs

/-! # Transport between access witnesses and per-thread summaries -/

public section

namespace Silmaril.Proofs.Logic.WhileInstitution.Effects

open Silmaril.Logic.WhileInstitution.Effects

universe u
variable {I : Type u} {T R S : Type} {o : I → Execution T R} {A : I → Prop}
variable {F : Footprint T R} {x : R} {k : Kind}

theorem mayRace_static (h : Covers o A F) : MayRace o A x → StaticMayRace F x := by
  rintro ⟨i, hi, e, d, ⟨he, hd, hk⟩, hne, _, _⟩
  exact ⟨_, _, _, _, hne, hk,
    h ⟨i, hi, e, rfl, rfl, he⟩, h ⟨i, hi, d, rfl, rfl, hd⟩⟩

theorem may_iff_footprint : May o A k x ↔ ∃ t, footprint o A t k x := by
  constructor
  · rintro ⟨i, hi, e, hk, hx⟩
    exact ⟨_, i, hi, e, rfl, hk, hx⟩
  · rintro ⟨_, i, hi, e, _, hk, hx⟩
    exact ⟨i, hi, e, hk, hx⟩

theorem footprint_rename (f : R → S) (t : T) (y : S) :
    footprint (Execution.rename f ∘ o) A t k y ↔ (footprint o A).rename f t k y := by
  constructor
  · rintro ⟨i, hi, e, ht, hk, hy⟩
    exact ⟨_, ⟨i, hi, e, ht, hk, rfl⟩, hy⟩
  · rintro ⟨_, ⟨i, hi, e, ht, hk, rfl⟩, hy⟩
    exact ⟨i, hi, e, ht, hk, hy⟩

theorem accesses_rename (f : R → S) (p : Execution T R) (y : S) :
    (p.rename f).Accesses k y ↔ ∃ x, p.Accesses k x ∧ f x = y := by
  constructor
  · rintro ⟨e, hk, hy⟩
    exact ⟨_, ⟨e, hk, rfl⟩, hy⟩
  · rintro ⟨_, ⟨e, hk, rfl⟩, hy⟩
    exact ⟨e, hk, hy⟩

end Silmaril.Proofs.Logic.WhileInstitution.Effects
