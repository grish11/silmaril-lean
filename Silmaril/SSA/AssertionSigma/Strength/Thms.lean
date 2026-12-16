module

public import Silmaril.SSA.AssertionSigma.Strength.Defs
import Silmaril.Proofs.SSA.AssertionSigma.Strength

/-! Strength laws on open partial graphs. -/

@[expose] public section

namespace Silmaril.SSA.AssertionSigma.Dominance

open CategoryTheory MonoidalCategory Opposite

universe u

variable {C : Type u} [SmallCategory C] (D : Dominance C) {A B E U V : PSh C}

theorem graph_eta (A : PSh C) : D.graphEquiv A A (D.lifting.η.app A) = D.ofHom (𝟙 A) :=
  Proofs.graph_eta D A

theorem graph_precomp (f : A ⟶ B) (g : B ⟶ D.lifting.obj E) :
    D.graphEquiv _ _ (f ≫ g) = (D.ofHom f).comp (D.graphEquiv _ _ g) :=
  Proofs.graph_precomp D f g

theorem graph_kleisli (f : A ⟶ D.lifting.obj B) (g : B ⟶ D.lifting.obj E) :
    D.graphEquiv _ _ (f ≫ D.lifting.map g ≫ D.lifting.μ.app E) =
      (D.graphEquiv _ _ f).comp (D.graphEquiv _ _ g) :=
  Proofs.graph_kleisli D f g

theorem graph_postcomp (f : A ⟶ D.lifting.obj B) (g : B ⟶ E) :
    D.graphEquiv _ _ (f ≫ D.lifting.map g) = (D.graphEquiv _ _ f).comp (D.ofHom g) :=
  Proofs.graph_postcomp D f g

theorem graph_act (U : PSh C) (f : A ⟶ D.lifting.obj B) :
    D.graphEquiv _ _ (U ◁ f ≫ D.str U B) = (D.graphEquiv _ _ f).act U :=
  Proofs.graph_act D U f

/-- The original partial-element monad, with its contextual strength.
This needs neither falsity nor any countable closure. -/
@[implicit_reducible] def strong : SSA.StrongMonad (PSh C) where
  toMonad := D.lifting
  str := D.str
  str_naturality := by exact Proofs.str_naturality D
  str_leftUnitor := by exact Proofs.str_unit D
  str_associator := by exact Proofs.str_assoc D
  str_eta := by exact Proofs.str_eta D
  str_mu := by exact Proofs.str_mu D

end Silmaril.SSA.AssertionSigma.Dominance
