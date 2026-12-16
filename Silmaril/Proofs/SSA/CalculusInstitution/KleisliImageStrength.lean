module

public import Silmaril.SSA.CalculusInstitution.KleisliImageDefs

/-!
Transport of the Freyd action through a natural representing isomorphism.
This generalizes the strength calculation of StrongIndexed for EEC†.
-/

public section

namespace Silmaril.Proofs.SSA.CalculusInstitution.KleisliImage

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open _root_.SSA (IndexedFreyd Distributive)
open scoped _root_.SSA
open Silmaril.SSA.CalculusInstitution.Freyd.KleisliImage

universe u v w
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  {K : IndexedFreyd.{w} V} (r : Representation K) {Δ Δ' A B C : V}

private theorem natural_left (u : Δ ⟶ Δ') (A : V) :
    u ▷ r.obj A ≫ r.strength Δ' A = r.strength Δ A ≫ r.monad.map (u ▷ A) := by
  have h := congrArg r.encode (K.act_natural u (r.generic A))
  rw [r.encode_before, r.encode_after] at h
  exact h

private theorem natural_right (Δ : V) (f : A ⟶ B) :
    Δ ◁ r.monad.map f ≫ r.strength Δ B = r.strength Δ A ≫ r.monad.map (Δ ◁ f) := by
  have h := congrArg r.encode (K.act_comp Δ (r.generic A) (K.pure f))
  erw [r.encode_act, r.encode_after, r.encode_generic, Category.id_comp, K.act_pure, r.encode_after] at h
  exact h

theorem natural (u : Δ ⟶ Δ') (f : A ⟶ B) :
    (u ⊗ₘ r.monad.map f) ≫ r.strength Δ' B = r.strength Δ A ≫ r.monad.map (u ⊗ₘ f) := by
  erw [tensorHom_def, Category.assoc, natural_right, ← Category.assoc, natural_left,
    Category.assoc, ← Functor.map_comp, ← tensorHom_def]
  rfl

theorem unitor (A : V) :
    r.strength (𝟙_ V) A ≫ r.monad.map (λ_ A).hom = (λ_ (r.obj A)).hom := by
  have h := congrArg r.encode (K.act_unit (r.generic A))
  rw [r.encode_after, r.encode_before, r.encode_generic, Category.comp_id] at h
  exact h

theorem associator (Δ Δ' A : V) :
    r.strength (Δ ⊗ Δ') A ≫ r.monad.map (α_ Δ Δ' A).hom =
      (α_ Δ Δ' (r.obj A)).hom ≫ Δ ◁ r.strength Δ' A ≫ r.strength Δ (Δ' ⊗ A) := by
  have h := congrArg r.encode (K.act_assoc Δ Δ' (r.generic A))
  rw [r.encode_after, r.encode_before, r.encode_act Δ] at h
  exact h

theorem eta (Δ A : V) : Δ ◁ r.unit A ≫ r.strength Δ A = r.unit (Δ ⊗ A) := by
  have h := congrArg r.encode (K.act_pure Δ (𝟙 A))
  rw [r.encode_act, whiskerLeft_id] at h
  exact h

theorem mu (Δ A : V) :
    Δ ◁ r.monad.μ.app A ≫ r.strength Δ A =
      r.strength Δ (r.obj A) ≫ r.monad.map (r.strength Δ A) ≫ r.monad.μ.app (Δ ⊗ A) := by
  have h := congrArg r.encode (K.act_comp Δ (r.generic (r.obj A)) (r.generic A))
  rw [r.encode_act, r.encode_comp, r.encode_comp, r.encode_generic, r.encode_generic, Category.id_comp] at h
  erw [r.triple.monad_extend]
  exact h

theorem bind (f : K.Hom Δ A) (g : K.Hom (Δ ⊗ A) B) :
    r.encode (K.bind f g) = lift (𝟙 Δ) (r.encode f) ≫ r.strength Δ A ≫ r.extend (r.encode g) := by
  rw [← K.toFreyd_toIndexed_bind]
  change r.encode (K.comp (K.pure (lift (𝟙 Δ) (𝟙 Δ))) (K.comp (K.act Δ f) g)) = _
  rw [r.encode_before, r.encode_comp, r.encode_act, Category.assoc, lift_whiskerLeft_assoc, Category.id_comp]

theorem case (f : K.Hom (Δ ⊗ A) C) (g : K.Hom (Δ ⊗ B) C) :
    r.encode (K.case f g) = Distributive.case (r.encode f) (r.encode g) := by
  apply Distributive.case_ext
  · rw [Distributive.inl_case, ← r.encode_reidx, K.inl_case]
  · rw [Distributive.inr_case, ← r.encode_reidx, K.inr_case]

theorem copair (f : K.Hom A C) (g : K.Hom B C) :
    r.encode (K.copair f g) = Distributive.desc (r.encode f) (r.encode g) := by
  apply Distributive.desc_ext
  · rw [Distributive.inl_desc, ← r.encode_before, K.inl_copair]
  · rw [Distributive.inr_desc, ← r.encode_before, K.inr_copair]

end Silmaril.Proofs.SSA.CalculusInstitution.KleisliImage
