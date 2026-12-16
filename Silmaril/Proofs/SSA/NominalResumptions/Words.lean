module

public import Silmaril.SSA.NominalResumptions.Existence

@[expose] public section

namespace Silmaril.SSA.NominalResumptions

open _root_.SSA _root_.SSA.Nom HeapSlice CategoryTheory Limits

namespace Proofs

variable {A : Type} [DecidableEq A] (H : NomSet A)

theorem word_supported (w : List H.carrier) :
    ∃ B : Finset A, ∀ π : FinPerm A, (∀ a ∈ (B : Set A), π a = a) → w.map (π • ·) = w := by
  induction w with
  | nil => exact ⟨∅, fun _ _ => rfl⟩
  | cons x w ih =>
    obtain ⟨s, hs⟩ := Nominal.exists_supports (𝔸 := A) x
    obtain ⟨t, ht⟩ := ih
    refine ⟨s ∪ t, fun π h => ?_⟩
    rw [Finset.coe_union] at h
    rw [List.map_cons, hs π (fun a ha => h a (.inl ha)), ht π (fun a ha => h a (.inr ha))]

end Proofs
end Silmaril.SSA.NominalResumptions
