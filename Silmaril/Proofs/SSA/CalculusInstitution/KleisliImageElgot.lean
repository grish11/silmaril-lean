module

public import Silmaril.SSA.CalculusInstitution.KleisliImageStrength

/-! # Transport of ordinary dagger through representability -/

public section

namespace Silmaril.Proofs.SSA.CalculusInstitution.KleisliImage

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open _root_.SSA (IndexedElgotFreyd Distributive)
open _root_.SSA.Distributive (desc inl inr distl)
open scoped _root_.SSA
open Silmaril.SSA.CalculusInstitution.Freyd.KleisliImage

universe u v w
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  {E : IndexedElgotFreyd.{w} V} (r : Representation E.toIndexedFreyd) {A B C : V}

theorem fixpoint (f : A ⟶ r.obj (B ⊕ₒ A)) :
    r.dagger f = f ≫ r.strong.ext (desc (r.unit B) (r.dagger f)) := by
  have h := congrArg r.encode (E.fixpoint (r.decode f))
  rw [r.encode_comp, r.encode_copair, r.encode_decode] at h
  erw [r.ext_eq]
  exact h

theorem naturality (f : A ⟶ r.obj (B ⊕ₒ A)) (g : B ⟶ r.obj C) :
    r.dagger f ≫ r.strong.ext g = r.dagger (f ≫ r.strong.ext
      (desc (g ≫ r.monad.map (inl C A)) (inr C A ≫ r.unit (C ⊕ₒ A)))) := by
  have h := congrArg r.encode (E.naturality (r.decode f) (r.decode g))
  rw [r.encode_comp, r.encode_dagger, r.encode_dagger, r.encode_comp,
    r.encode_copair, r.encode_after, r.encode_pure] at h
  simp only [r.encode_decode] at h
  erw [r.ext_eq, r.ext_eq]
  exact h

theorem codiagonal (f : A ⟶ r.obj ((B ⊕ₒ A) ⊕ₒ A)) :
    r.dagger (f ≫ r.monad.map (desc (𝟙 (B ⊕ₒ A)) (inr B A))) = r.dagger (r.dagger f) := by
  have h := congrArg r.encode (E.codiagonal (r.decode f))
  simp only [r.encode_dagger, r.encode_after, r.encode_decode] at h
  exact h

theorem uniformity (f : A ⟶ r.obj (B ⊕ₒ A)) (g : C ⟶ r.obj (B ⊕ₒ C)) (u : A ⟶ C)
    (h : f ≫ r.monad.map (desc (inl B C) (u ≫ inr B C)) = u ≫ g) :
    r.dagger f = u ≫ r.dagger g := by
  have k : E.comp (r.decode f) (E.pure (desc (inl B C) (u ≫ inr B C))) =
      E.comp (E.pure u) (r.decode g) := by
    apply r.encode_injective
    rw [r.encode_after, r.encode_before, r.encode_decode, r.encode_decode]
    exact h
  have z := congrArg r.encode (E.uniformity _ _ _ k)
  rw [r.encode_before] at z
  exact z

theorem dagger_strength (Δ : V) (f : A ⟶ r.obj (B ⊕ₒ A)) :
    Δ ◁ r.dagger f ≫ r.strength Δ B =
      r.dagger (Δ ◁ f ≫ r.strength Δ (B ⊕ₒ A) ≫ r.monad.map (distl Δ B A)) := by
  have h := congrArg r.encode (E.strength Δ (r.decode f))
  rw [r.encode_act, r.encode_dagger, r.encode_dagger, r.encode_after, r.encode_act,
    r.encode_decode] at h
  erw [Category.assoc] at h
  exact h

end Silmaril.Proofs.SSA.CalculusInstitution.KleisliImage
