module

public import Silmaril.SSA.SequentialFoundations.Enrichment.Defs

/-! # Enrichment and the contextual Kleisli forms of Neel Krishnaswami's EEC† model -/

@[expose] public section

namespace SSA.SequentialFoundations.Proofs

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

universe u v
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  (M : Model V) {Γ Δ Θ A B C : V} {P Q R : M.Obj}

/-- Recovery holds at every context, even if global points do not separate maps. -/
theorem homComp_apply (f : Γ ⟶ M.hom P Q) (g : Γ ⟶ M.hom Q R) :
    lift f g ≫ homComp M P Q R = M.comp f g := by
  rw [homComp, M.reidx_comp, lift_fst, lift_snd]

theorem homComp_unique (k : M.hom P Q ⊗ M.hom Q R ⟶ M.hom P R)
    (h : ∀ (Γ : V) (f : Γ ⟶ M.hom P Q) (g : Γ ⟶ M.hom Q R), lift f g ≫ k = M.comp f g) :
    k = homComp M P Q R := by
  simpa [homComp] using h _ (fst _ _) (snd _ _)

theorem enriched_id_comp (X Y : M.Obj) :
    (λ_ (M.hom X Y)).inv ≫ M.id X ▷ _ ≫ homComp M X X Y = 𝟙 _ := by
  simp [homComp, M.reidx_comp, M.id_comp]

theorem enriched_comp_id (X Y : M.Obj) :
    (ρ_ (M.hom X Y)).inv ≫ _ ◁ M.id Y ≫ homComp M X Y Y = 𝟙 _ := by
  simp [homComp, M.reidx_comp, M.comp_id]

theorem enriched_assoc (W X Y Z : M.Obj) :
    (α_ _ _ _).inv ≫ homComp M W X Y ▷ _ ≫ homComp M W Y Z =
      _ ◁ homComp M X Y Z ≫ homComp M W X Z := by
  simp [homComp, M.reidx_comp, M.assoc]

variable {X : V → M.Obj} (c : ∀ A, M.Copow M.I A (X A))

theorem ofK_pull (u : Δ ⟶ Γ) (f : M.Kd.Hom (Γ ⊗ A) B) :
    u ≫ Model.ofK (c A) (c B) f = Model.ofK (c A) (c B) (M.Kd.reidx (u ▷ A) f) := by
  apply Model.toK_injective (c A) (c B)
  rw [Model.toK_reidx, Model.toK_ofK, Model.toK_ofK]

theorem ofK_sequence (f : M.Kd.Hom (Γ ⊗ A) B) (g : M.Kd.Hom (Γ ⊗ B) C) :
    Model.ofK (c A) (c C) (sequence M.Kd f g) =
      M.comp (Model.ofK (c A) (c B) f) (Model.ofK (c B) (c C) g) := by
  apply Model.toK_injective (c A) (c C)
  rw [Model.toK_comp (c A) (c B) (c C), Model.toK_ofK, Model.toK_ofK, Model.toK_ofK]
  rfl

end SSA.SequentialFoundations.Proofs
