module

public import Silmaril.SSA.SequentialFoundations.Fibre.Defs
import Silmaril.Proofs.SSA.SequentialFoundations.Fibre

/-! # Context categories and reindexing for Neel Krishnaswami's indexed Freyd laws -/

@[expose] public section

namespace SSA.SequentialFoundations

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

universe u v w
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  (K : IndexedFreyd.{w} V) {Γ Δ Θ A B C D : V}

theorem sequence_assoc (f : K.Hom (Γ ⊗ A) B) (g : K.Hom (Γ ⊗ B) C) (h : K.Hom (Γ ⊗ C) D) :
    sequence K (sequence K f g) h = sequence K f (sequence K g h) :=
  Proofs.sequence_assoc K f g h

theorem reindex_sequence (u : Δ ⟶ Γ) (f : K.Hom (Γ ⊗ A) B) (g : K.Hom (Γ ⊗ B) C) :
    K.reidx (u ▷ A) (sequence K f g) =
      sequence K (K.reidx (u ▷ A) f) (K.reidx (u ▷ B) g) :=
  Proofs.reindex_sequence K u f g

theorem sequence_pure (f : Γ ⊗ A ⟶ B) (g : K.Hom (Γ ⊗ B) C) :
    sequence K (K.pure f) g = K.reidx (lift (fst Γ A) f) g :=
  Proofs.sequence_pure K f g

instance (Γ : V) : Category.{w} (Fibre K Γ) where
  Hom X Y := K.Hom (Γ ⊗ X.val) Y.val
  id X := K.pure (snd Γ X.val)
  comp := sequence K
  id_comp := K.pure_snd_bind
  comp_id f := by simp only [sequence, K.reidx_pure, whiskerRight_snd, K.bind_pure]
  assoc := sequence_assoc K

/-- Contravariant change of parameter. -/
def reindex (u : Δ ⟶ Γ) : Fibre K Γ ⥤ Fibre K Δ where
  obj A := ⟨A.val⟩
  map {A} _ := K.reidx (u ▷ A.val)
  map_id A := by
    change K.reidx (u ▷ A.val) (K.pure (snd Γ A.val)) = _
    rw [K.reidx_pure, whiskerRight_snd]; rfl
  map_comp := reindex_sequence K u

theorem reindex_id (Γ : V) : reindex K (𝟙 Γ) = 𝟭 (Fibre K Γ) := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) ?_
  intro X Y f
  simp [reindex]

theorem reindex_comp (u : Δ ⟶ Γ) (v : Θ ⟶ Δ) :
    reindex K (v ≫ u) = reindex K u ⋙ reindex K v := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) ?_
  intro X Y f
  simp [reindex, comp_whiskerRight]

theorem left_case (f : K.Hom (Γ ⊗ A) C) (g : K.Hom (Γ ⊗ B) C) :
    sequence K (K.pure (snd Γ A ≫ Distributive.inl A B)) (K.case f g) = f :=
  Proofs.left_case K f g

theorem right_case (f : K.Hom (Γ ⊗ A) C) (g : K.Hom (Γ ⊗ B) C) :
    sequence K (K.pure (snd Γ B ≫ Distributive.inr A B)) (K.case f g) = g :=
  Proofs.right_case K f g

theorem unique_case (f : K.Hom (Γ ⊗ A) C) (g : K.Hom (Γ ⊗ B) C) (m : K.Hom (Γ ⊗ (A ⊕ₒ B)) C)
    (hl : sequence K (K.pure (snd Γ A ≫ Distributive.inl A B)) m = f)
    (hr : sequence K (K.pure (snd Γ B ≫ Distributive.inr A B)) m = g) : m = K.case f g :=
  Proofs.unique_case K f g m hl hr

/-- Injections of the chosen value sum, lifted into the fibre. -/
def cofan (Γ A B : V) : Limits.BinaryCofan (Fibre.mk A : Fibre K Γ) ⟨B⟩ :=
  Limits.BinaryCofan.mk (P := ⟨A ⊕ₒ B⟩)
    (K.pure (snd Γ A ≫ Distributive.inl A B)) (K.pure (snd Γ B ≫ Distributive.inr A B))

def sumColimit (Γ A B : V) : Limits.IsColimit (cofan K Γ A B) :=
  Limits.BinaryCofan.IsColimit.mk _ (fun f g => K.case f g)
    (left_case K) (right_case K) (unique_case K)

def zeroInitial (Γ : V) : Limits.IsInitial (Fibre.mk (𝟘_ V) : Fibre K Γ) :=
  Limits.IsInitial.ofUniqueHom (fun _ => K.abort) (fun _ _ => K.abort_ext _ _)

end SSA.SequentialFoundations
