module

public import Silmaril.Logic.Pomset.Defs

public section

namespace Silmaril.Proofs.Logic.Pomset

open Silmaril.Logic.Pomset Silmaril.Semantics

universe u v w

variable {L : Type v} {K : Type w}

theorem generate_le_iff (Γ : Set (Pomset.{u} L)) (B : Behaviour.{u} L) :
    generate Γ ≤ B ↔ Γ ⊆ B.val := by
  constructor
  · exact fun h P hP => h ⟨P, hP, ⟨Pomset.Iso.refl P⟩⟩
  · rintro h Q ⟨P, hP, ⟨i⟩⟩
    exact B.property i (h hP)

theorem entails_iff (Γ : Set (Pomset.{u} L)) (Q : Pomset.{u} L) :
    (institution.{u, v}.room L).Entails Γ Q ↔ ∃ P ∈ Γ, Nonempty (Pomset.Iso P Q) := by
  constructor
  · intro h
    exact h (generate Γ) ((generate_le_iff Γ _).mp le_rfl)
  · intro h B hB
    exact ((generate_le_iff Γ B).mpr hB) h

theorem reduct_image (f : L → K) (hf : Function.Injective f) (A : Behaviour.{u} L) :
    reduct f (image f A) = A := by
  apply le_antisymm
  · rintro Q ⟨_, ⟨P, hP, rfl⟩, ⟨i⟩⟩
    exact A.property (P := P) ⟨i.toEquiv, i.lt_iff, fun a => hf (i.label_eq a)⟩ hP
  · exact fun P hP => ⟨_, ⟨P, hP, rfl⟩, ⟨Pomset.Iso.refl _⟩⟩

theorem surjective_reduct_iff (f : L → K) :
    Function.Surjective (reduct.{u} f) ↔ Function.Injective f := by
  constructor
  · intro h x y hxy
    obtain ⟨B, hB⟩ := h (generate {Pomset.single x})
    have hx : Pomset.single x ∈ (reduct f B).val := by
      rw [hB]
      exact ⟨_, rfl, ⟨Pomset.Iso.refl _⟩⟩
    change Pomset.single (f x) ∈ B.val at hx
    rw [hxy] at hx
    change Pomset.single y ∈ (reduct f B).val at hx
    rw [hB] at hx
    obtain ⟨_, rfl, ⟨i⟩⟩ := hx
    exact (i.label_eq PUnit.unit).symm
  · exact fun hf A => ⟨image f A, reduct_image f hf A⟩

end Silmaril.Proofs.Logic.Pomset
