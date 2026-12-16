module

public import Silmaril.SSA.AssertionSigma.Strength.Thms

/-!
# Presheaf coproducts and finite unfoldings

Neel Krishnaswami, *SSA v2*, `notes/lab-sigma.md` §§4.4, 7.
Exit and state types can both vary with the stage.
-/

@[expose] public section

namespace Silmaril.SSA.AssertionSigma.Dominance

open CategoryTheory MonoidalCategory Opposite _root_.SSA

universe u

variable {C : Type u} [SmallCategory C] {D : Dominance C} {A B E U : PSh C}

/-- The pointwise sum gives the usual coproduct in every context. -/
def plus (A B : PSh C) : PSh C where
  obj i := A.obj i ⊕ B.obj i
  map f := ↾Sum.map (A.map f) (B.map f)
  map_id _ := by ext (x | y) : 3 <;> simp
  map_comp _ _ := by ext (x | y) : 3 <;> simp

def caseMap (f : U ⊗ A ⟶ E) (g : U ⊗ B ⟶ E) : U ⊗ plus A B ⟶ E where
  app i := Distributive.case (Δ := U.obj i) (A := A.obj i) (B := B.obj i) (f.app i) (g.app i)
  naturality i _ h := by
    ext ⟨d, x | y⟩ : 3
    · exact f.naturality_apply h ((d, x) : (U ⊗ A).obj i)
    · exact g.naturality_apply h ((d, y) : (U ⊗ B).obj i)

scoped instance distributive : Distributive (PSh C) where
  zero := (Functor.const _).obj PEmpty
  sum := plus
  inl _ _ := { app _ := ↾Sum.inl, naturality _ _ _ := rfl }
  inr _ _ := { app _ := ↾Sum.inr, naturality _ _ _ := rfl }
  case := caseMap
  inl_case _ _ := rfl
  inr_case _ _ := rfl
  case_ext hl hr := by
    ext i : 2
    exact Distributive.case_ext (NatTrans.congr_app hl i) (NatTrans.congr_app hr i)
  abort := { app _ := ↾fun p => p.2.elim, naturality _ _ _ := by ext ⟨_, e⟩ : 3; exact e.elim }
  abort_ext _ _ := by ext i ⟨_, e⟩ : 5; exact e.elim

/-- Branch by the tag. Definedness is tested on the chosen branch only. -/
def Map.copair (p : D.Map A E) (q : D.Map B E) : D.Map (A ⊕ₒ B) E where
  val i := Sum.elim (p.val i) (q.val i)
  single {i x y z} h k := by cases x <;> first | exact p.single h k | exact q.single h k
  restrict f x _ h := by cases x <;> first | exact p.restrict f h | exact q.restrict f h
  domain_open x := by cases x <;> first | exact p.domain_open _ | exact q.domain_open _

/-- A single loop unfolding. -/
def Map.unroll (p : D.Map A (B ⊕ₒ A)) (r : D.Map A B) : D.Map A B :=
  p.comp ((D.ofHom (𝟙 B)).copair r)

variable (D) [HasIteration D]

/-- Nowhere defined, at every stage. -/
def nowhere (A B : PSh C) : D.Map A B where
  val _ _ := ∅
  single h _ := h.elim
  restrict _ _ _ h := h.elim
  domain_open _ := by
    convert HasIteration.empty (D := D) _ using 1
    ext; simp [PartialGraph.domain]

variable {D}

/-- Runs with at most n invocations of the loop body. -/
def Map.approx (p : D.Map A (B ⊕ₒ A)) : ℕ → D.Map A B
  | 0 => D.nowhere A B
  | n + 1 => p.unroll (p.approx n)

end Silmaril.SSA.AssertionSigma.Dominance
