module

public import Silmaril.SSA.SequentialFoundations.Fibre.Defs

/-! # Context categories and reindexing for Neel Krishnaswami's indexed Freyd laws -/

@[expose] public section

namespace SSA.SequentialFoundations.Proofs

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

universe u v w
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  (K : IndexedFreyd.{w} V) {Γ Δ Θ A B C D : V}

theorem sequence_assoc (f : K.Hom (Γ ⊗ A) B) (g : K.Hom (Γ ⊗ B) C) (h : K.Hom (Γ ⊗ C) D) :
    sequence K (sequence K f g) h = sequence K f (sequence K g h) := by
  unfold sequence
  rw [K.bind_assoc, K.reidx_bind, K.reidx_reidx, K.reidx_reidx,
    ← comp_whiskerRight, ← comp_whiskerRight, whiskerRight_fst]

theorem reindex_sequence (u : Δ ⟶ Γ) (f : K.Hom (Γ ⊗ A) B) (g : K.Hom (Γ ⊗ B) C) :
    K.reidx (u ▷ A) (sequence K f g) =
      sequence K (K.reidx (u ▷ A) f) (K.reidx (u ▷ B) g) := by
  unfold sequence
  rw [K.reidx_bind, K.reidx_reidx, K.reidx_reidx,
    ← comp_whiskerRight, ← comp_whiskerRight, whiskerRight_fst]

theorem sequence_pure (f : Γ ⊗ A ⟶ B) (g : K.Hom (Γ ⊗ B) C) :
    sequence K (K.pure f) g = K.reidx (lift (fst Γ A) f) g := by
  unfold sequence
  rw [K.pure_bind, K.reidx_reidx, lift_whiskerRight, Category.id_comp]

private theorem sequence_const (u : A ⟶ B) (g : K.Hom (Γ ⊗ B) C) :
    sequence K (K.pure (snd Γ A ≫ u)) g = K.reidx (Γ ◁ u) g := by
  rw [sequence_pure]
  congr 1
  ext <;> simp

theorem left_case (f : K.Hom (Γ ⊗ A) C) (g : K.Hom (Γ ⊗ B) C) :
    sequence K (K.pure (snd Γ A ≫ Distributive.inl A B)) (K.case f g) = f := by
  rw [sequence_const, K.inl_case]

theorem right_case (f : K.Hom (Γ ⊗ A) C) (g : K.Hom (Γ ⊗ B) C) :
    sequence K (K.pure (snd Γ B ≫ Distributive.inr A B)) (K.case f g) = g := by
  rw [sequence_const, K.inr_case]

theorem unique_case (f : K.Hom (Γ ⊗ A) C) (g : K.Hom (Γ ⊗ B) C) (m : K.Hom (Γ ⊗ (A ⊕ₒ B)) C)
    (hl : sequence K (K.pure (snd Γ A ≫ Distributive.inl A B)) m = f)
    (hr : sequence K (K.pure (snd Γ B ≫ Distributive.inr A B)) m = g) : m = K.case f g := by
  rw [sequence_const] at hl hr
  rw [← hl, ← hr, K.case_eta]

end SSA.SequentialFoundations.Proofs
