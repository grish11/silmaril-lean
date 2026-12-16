module

public import Silmaril.SSA.SequentialFoundations.Enrichment.Defs
import Silmaril.Proofs.SSA.SequentialFoundations.Enrichment

/-! # Enrichment and the contextual Kleisli forms of Neel Krishnaswami's EEC† model -/

@[expose] public section

namespace SSA.SequentialFoundations

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

universe u v
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  (M : Model V) {Γ Δ Θ A B C : V} {P Q R : M.Obj}

/-- Recovery holds at every context, even if global points do not separate maps. -/
theorem homComp_apply (f : Γ ⟶ M.hom P Q) (g : Γ ⟶ M.hom Q R) :
    lift f g ≫ homComp M P Q R = M.comp f g :=
  Proofs.homComp_apply M f g

theorem homComp_unique (k : M.hom P Q ⊗ M.hom Q R ⟶ M.hom P R)
    (h : ∀ (Γ : V) (f : Γ ⟶ M.hom P Q) (g : Γ ⟶ M.hom Q R), lift f g ≫ k = M.comp f g) :
    k = homComp M P Q R :=
  Proofs.homComp_unique M k h

/-- The native enrichment with exactly the model's hom objects and identities. -/
@[instance_reducible] def enriched : EnrichedCategory V M.Obj where
  Hom := M.hom
  id := M.id
  comp := homComp M
  id_comp := by exact Proofs.enriched_id_comp M
  comp_id := by exact Proofs.enriched_comp_id M
  assoc := by exact Proofs.enriched_assoc M

theorem pull_id (Γ : V) : pull M (𝟙 Γ) = 𝟭 (Context M Γ) := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) ?_
  intro X Y f
  exact heq_of_eq (Category.id_comp (show Γ ⟶ M.hom X.val Y.val from f))

theorem pull_comp (u : Δ ⟶ Γ) (v : Θ ⟶ Δ) :
    pull M (v ≫ u) = pull M u ⋙ pull M v := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) ?_
  intro X Y f
  exact heq_of_eq (Category.assoc v u (show Γ ⟶ M.hom X.val Y.val from f))

/-- In the terminal context these arrows are precisely those of the copower adjunction. -/
def atUnit : Context M (𝟙_ V) ⥤ Silmaril.SSA.StrongIndexed.Computation M where
  obj P := P.val
  map f := f
  map_id P := by change toUnit (𝟙_ V) ≫ M.id P.val = M.id P.val; simp
  map_comp _ _ := rfl

def atUnitFullyFaithful : (atUnit M).FullyFaithful where
  preimage f := f
  map_preimage _ := rfl
  preimage_map _ := rfl

variable {X : V → M.Obj} (c : ∀ A, M.Copow M.I A (X A))

theorem ofK_pull (u : Δ ⟶ Γ) (f : M.Kd.Hom (Γ ⊗ A) B) :
    u ≫ Model.ofK (c A) (c B) f = Model.ofK (c A) (c B) (M.Kd.reidx (u ▷ A) f) :=
  Proofs.ofK_pull M c u f

theorem ofK_sequence (f : M.Kd.Hom (Γ ⊗ A) B) (g : M.Kd.Hom (Γ ⊗ B) C) :
    Model.ofK (c A) (c C) (sequence M.Kd f g) =
      M.comp (Model.ofK (c A) (c B) f) (Model.ofK (c B) (c C) g) :=
  Proofs.ofK_sequence M c f g

/-- Any chosen family of copowers gives the same contextual sequencing. -/
def realize (Γ : V) : Fibre M.Kd Γ ⥤ Context M Γ where
  obj A := ⟨X A.val⟩
  map {A B} := Model.ofK (c A.val) (c B.val)
  map_id A := by
    change Model.ofK _ _ (M.Kd.pure (snd _ _)) = _
    rw [← Model.toK_id (c A.val), Model.ofK_toK]; rfl
  map_comp := ofK_sequence M c

def realizeFullyFaithful (Γ : V) : (realize M c Γ).FullyFaithful where
  preimage {A B} := Model.toK (c A.val) (c B.val)
  map_preimage := Model.ofK_toK _ _
  preimage_map := Model.toK_ofK _ _

/-- Changing the context commutes with realizing either calculus. -/
theorem realize_pull (u : Δ ⟶ Γ) :
    realize M c Γ ⋙ pull M u = reindex M.Kd u ⋙ realize M c Δ := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) ?_
  intro A B f
  exact heq_of_eq (ofK_pull M c u f)

/-- Direct arrows act between the chosen copowers of the unit. -/
def direct (Γ : V) : Fibre M.Kd Γ ⥤ Context M Γ :=
  realize M (Model.Copow.free M M.I) Γ

/-- Label arrows act in reverse between powers of the answer. -/
def label (Γ : V) : Fibre M.Kl Γ ⥤ Context M.dual Γ :=
  direct M.dual Γ

/-- Identification with the chosen copower. In the dual its inverse gives
the comparison to the chosen power in the original computation category. -/
def comparison (a : M.Copow M.I A P) (Γ : V) :
    (Context.mk P : Context M Γ) ≅ ⟨M.cop A M.I⟩ where
  hom := a.phi Γ
  inv := a.phiInv Γ
  hom_inv_id := a.phi_phiInv Γ
  inv_hom_id := a.phiInv_phi Γ

theorem comparison_unique (a : M.Copow M.I A P) (f : Γ ⟶ M.hom P (M.cop A M.I)) :
    M.comp (snd Γ A ≫ a.inn) (fst Γ A ≫ f) = snd Γ A ≫ M.inn A M.I ↔
      f = (comparison M a Γ).hom :=
  ⟨fun h => a.ext (h.trans (a.inn_cocur _).symm), fun h => h ▸ a.inn_cocur _⟩

/-- The empty-stoup bijection; dualizing gives the region bijection. -/
def emptyForm (a : M.Copow M.I A P) (Γ : V) : (Γ ⟶ M.hom M.I P) ≃ M.Kd.Hom Γ A where
  toFun := Model.toK₀ a
  invFun f := M.comp f (a.phiInv Γ)
  left_inv f := by simp only [Model.toK₀, M.assoc, a.phi_phiInv, M.comp_id]
  right_inv f := by simp only [Model.toK₀, M.assoc, a.phiInv_phi, M.comp_id]

end SSA.SequentialFoundations
