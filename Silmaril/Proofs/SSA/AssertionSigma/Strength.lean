module

public import Silmaril.SSA.AssertionSigma.Strength.Defs

/-! Strength laws on open partial graphs. -/

public section

namespace Silmaril.SSA.AssertionSigma.Dominance.Proofs

open CategoryTheory MonoidalCategory Opposite

universe u

variable {C : Type u} [SmallCategory C] (D : Dominance C) {A B E U V : PSh C}

theorem graph_eta (A : PSh C) : D.graphEquiv A A (D.lifting.η.app A) = D.ofHom (𝟙 A) :=
  (D.graphEquiv _ _).eq_symm_apply.mp (D.classify_id A).symm

theorem graph_precomp (f : A ⟶ B) (g : B ⟶ D.lifting.obj E) :
    D.graphEquiv _ _ (f ≫ g) = (D.ofHom f).comp (D.graphEquiv _ _ g) := by
  rw [← (D.graphEquiv _ _).eq_symm_apply]
  exact (congrArg (f ≫ ·) (D.classify_decode g).symm).trans (D.classify_comp f _).symm

theorem graph_kleisli (f : A ⟶ D.lifting.obj B) (g : B ⟶ D.lifting.obj E) :
    D.graphEquiv _ _ (f ≫ D.lifting.map g ≫ D.lifting.μ.app E) =
      (D.graphEquiv _ _ f).comp (D.graphEquiv _ _ g) := by
  rw [← (D.graphEquiv _ _).eq_symm_apply]
  have e := classify_kleisli (D.graphEquiv _ _ f) (D.graphEquiv _ _ g)
  change _ = (D.graphEquiv _ _).symm (D.graphEquiv _ _ f) ≫
    D.lifting.map ((D.graphEquiv _ _).symm (D.graphEquiv _ _ g)) ≫ D.lifting.μ.app E at e
  simp only [Equiv.symm_apply_apply] at e
  exact e.symm

theorem graph_postcomp (f : A ⟶ D.lifting.obj B) (g : B ⟶ E) :
    D.graphEquiv _ _ (f ≫ D.lifting.map g) = (D.graphEquiv _ _ f).comp (D.ofHom g) := by
  have e := graph_kleisli D f (g ≫ D.lifting.η.app E)
  rw [graph_precomp D g, graph_eta, comp_id, Functor.map_comp, Category.assoc,
    D.lifting.right_unit, Category.comp_id] at e
  exact e

theorem graph_act (U : PSh C) (f : A ⟶ D.lifting.obj B) :
    D.graphEquiv _ _ (U ◁ f ≫ D.str U B) = (D.graphEquiv _ _ f).act U := by
  rw [graph_precomp, str, Equiv.apply_symm_apply]
  ext i x y
  rw [ofHom_comp_val]
  rfl

private theorem graph_str (U A : PSh C) :
    D.graphEquiv _ _ (D.str U A) = (D.graphEquiv _ A (𝟙 _)).act U :=
  Equiv.apply_symm_apply _ _

private theorem graph_map (f : A ⟶ B) :
    D.graphEquiv _ _ (D.lifting.map f) = (D.graphEquiv _ A (𝟙 _)).comp (D.ofHom f) := by
  rw [← graph_postcomp, Category.id_comp]

private theorem graph_mu (A : PSh C) :
    D.graphEquiv (D.lifting.obj (D.lifting.obj A)) A (D.lifting.μ.app A) =
      (D.graphEquiv _ (D.lifting.obj A) (𝟙 _)).comp (D.graphEquiv _ A (𝟙 _)) := by
  rw [← graph_kleisli, D.lifting.map_id, Category.id_comp, Category.id_comp]

theorem str_naturality (u : U ⟶ V) (f : A ⟶ B) :
    (u ⊗ₘ D.lifting.map f) ≫ D.str V B = D.str U A ≫ D.lifting.map (u ⊗ₘ f) := by
  apply (D.graphEquiv _ _).injective
  rw [tensorHom_def, Category.assoc, graph_precomp, graph_act, graph_map, graph_postcomp, graph_str]
  ext i a b
  rw [ofHom_comp_val]
  obtain ⟨d, x⟩ := a
  obtain ⟨e, y⟩ := b
  constructor
  · rintro ⟨hd, z, hz, hy⟩
    exact ⟨(d, z), ⟨rfl, hz⟩, Prod.ext hd hy⟩
  · rintro ⟨⟨d', z⟩, ⟨rfl, hz⟩, h⟩
    exact ⟨congrArg Prod.fst h, z, hz, congrArg Prod.snd h⟩

theorem str_unit (A : PSh C) :
    D.str (𝟙_ (PSh C)) A ≫ D.lifting.map (λ_ A).hom = (λ_ (D.lifting.obj A)).hom := by
  apply (D.graphEquiv _ _).injective
  rw [graph_postcomp, graph_str]
  ext i ⟨d, x⟩ y
  exact ⟨fun ⟨w, h, k⟩ => (show y = w.2 from k).symm ▸ h.2, fun h => ⟨(d, y), ⟨rfl, h⟩, rfl⟩⟩

theorem str_assoc (U V A : PSh C) :
    D.str (U ⊗ V) A ≫ D.lifting.map (α_ U V A).hom =
      (α_ U V (D.lifting.obj A)).hom ≫ U ◁ D.str V A ≫ D.str U (V ⊗ A) := by
  apply (D.graphEquiv _ _).injective
  rw [graph_postcomp, graph_precomp, graph_act, graph_str, graph_str]
  ext i a b
  rw [ofHom_comp_val]
  obtain ⟨⟨d, e⟩, x⟩ := a
  obtain ⟨d', e', y⟩ := b
  constructor
  · rintro ⟨⟨w, z⟩, ⟨rfl, hz⟩, h⟩
    change (d', e', y) = (d, e, z) at h
    cases h
    exact ⟨rfl, rfl, hz⟩
  · rintro ⟨rfl, rfl, hy⟩
    exact ⟨((d', e'), y), ⟨rfl, hy⟩, rfl⟩

theorem str_eta (U A : PSh C) :
    U ◁ D.lifting.η.app A ≫ D.str U A = D.lifting.η.app (U ⊗ A) := by
  apply (D.graphEquiv (U ⊗ A) _).injective
  rw [graph_act D U (A := A), graph_eta, graph_eta]
  ext i x y
  exact Prod.ext_iff.symm

theorem str_mu (U A : PSh C) :
    U ◁ D.lifting.μ.app A ≫ D.str U A =
      D.str U (D.lifting.obj A) ≫ D.lifting.map (D.str U A) ≫ D.lifting.μ.app (U ⊗ A) := by
  apply (D.graphEquiv (U ⊗ D.lifting.obj (D.lifting.obj A)) _).injective
  rw [graph_act D U (A := D.lifting.obj (D.lifting.obj A)), graph_mu, graph_kleisli, graph_str, graph_str]
  ext i ⟨d, x⟩ ⟨e, y⟩
  exact ⟨fun ⟨k, z, a, b⟩ => ⟨(d, z), ⟨rfl, a⟩, k, b⟩,
    fun ⟨w, ⟨k, a⟩, l, b⟩ => ⟨l.trans k, w.2, a, b⟩⟩

end Silmaril.SSA.AssertionSigma.Dominance.Proofs
