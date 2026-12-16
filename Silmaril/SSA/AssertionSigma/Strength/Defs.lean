module

public import Silmaril.SSA.AssertionSigma.Internal.Thms

/-! # Strength for the lifting monad of a presheaf dominance -/

@[expose] public section

namespace Silmaril.SSA.AssertionSigma.Dominance

open CategoryTheory MonoidalCategory Opposite

universe u

variable {C : Type u} [SmallCategory C] (D : Dominance C) {A B : PSh C}

/-- The graph presentation with the codomain written as the monad application. -/
def graphEquiv (A B : PSh C) : (A ⟶ D.lifting.obj B) ≃ D.Map A B :=
  (D.liftEquiv A B).symm

/-- Left action of a context on a partial computation. -/
def Map.act (U : PSh C) {D : Dominance C} (p : D.Map A B) :
    D.Map (U ⊗ A) (U ⊗ B) where
  val i z := {w | w.1 = z.1 ∧ w.2 ∈ p.val i z.2}
  single a b := Prod.ext (a.1.trans b.1.symm) (p.single a.2 b.2)
  restrict f _ _ h := ⟨congrArg (U.map f.op) h.1, p.restrict f h.2⟩
  domain_open z := by
    convert p.domain_open z.2 using 1
    ext j f
    exact ⟨fun ⟨w, _, h⟩ => ⟨w.2, h⟩, fun ⟨y, h⟩ => ⟨(U.map f.op z.1, y), rfl, h⟩⟩

/-- Run the generic partial computation while retaining its parameter. -/
def str (U A : PSh C) : U ⊗ D.lifting.obj A ⟶ D.lifting.obj (U ⊗ A) :=
  (D.graphEquiv _ _).symm (Map.act U (D.graphEquiv _ _ (𝟙 _)))

end Silmaril.SSA.AssertionSigma.Dominance
