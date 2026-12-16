module

public import Silmaril.SSA.HeapLocal.Algebra.Defs

/-! # Imposing equations on a local heap algebra -/

@[expose] public section

namespace Silmaril.SSA.HeapLocal.Algebra

open _root_.SSA _root_.SSA.Nom HeapSlice CategoryTheory
variable {A H : Type} [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H] {b : Bool}
  {X Y : Alg A H b}

/-- A presentation identifies pairs in the same fibre. No equivariance is required
of the list of generating pairs. The resulting congruence is equivariant. -/
structure Equations (X : Alg A H b) where
  rel : X.A → X.A → Prop
  fp {x y} : rel x y → X.A.fp x = X.A.fp y

namespace Equations

variable (E : Equations X)

def Models (f : X ⟶ Y) : Prop := ∀ x y, E.rel x y → underlying f x = underlying f y

/-- Intersection of the kernels of all solutions, in the original carrier universe. -/
def setoid : Setoid X.A.carrier where
  r x y := X.A.fp x = X.A.fp y ∧
    ∀ (Z : Alg A H b) (f : X ⟶ Z), E.Models f → underlying f x = underlying f y
  iseqv := ⟨fun _ => ⟨rfl, fun _ _ _ => rfl⟩,
    fun h => ⟨h.1.symm, fun Z f hf => (h.2 Z f hf).symm⟩,
    fun h k => ⟨h.1.trans k.1, fun Z f hf => (h.2 Z f hf).trans (k.2 Z f hf)⟩⟩

def Classes := Quotient E.setoid

def cls (x : X.A) : E.Classes := Quotient.mk _ x

theorem sound {x y : X.A} (h : E.rel x y) : E.cls x = E.cls y :=
  Quotient.sound ⟨E.fp h, fun _ _ hf => hf _ _ h⟩

theorem rename (π : FinPerm A) {x y : X.A} (h : E.setoid.r x y) :
    E.setoid.r (π • x) (π • y) :=
  ⟨by rw [X.A.fp_smul, X.A.fp_smul, h.1], fun Z f hf => by
    rw [(underlying f).map_smul, (underlying f).map_smul, h.2 Z f hf]⟩

instance : SMul (FinPerm A) E.Classes where
  smul π := Quotient.map (π • ·) (fun _ _ h => E.rename π h)

instance : Nominal A E.Classes where
  one_smul q := Quotient.inductionOn q fun x => congrArg E.cls (one_smul _ x)
  mul_smul π σ q := Quotient.inductionOn q fun x => congrArg E.cls (mul_smul π σ x)
  exists_supports q := Quotient.inductionOn q fun x =>
    ⟨supp x, fun π h => congrArg E.cls (supp_supports x π h)⟩

@[implicit_reducible] def family : Family A H where
  carrier := E.Classes
  fp := Quotient.lift X.A.fp fun _ _ h => h.1
  fp_smul π q := Quotient.inductionOn q (X.A.fp_smul π)

def proj : Hom X.A E.family := ⟨E.cls, fun _ _ => rfl, fun _ => rfl⟩

theorem proj_surj : Function.Surjective E.proj := fun q => Quotient.inductionOn q fun x => ⟨x, rfl⟩

def lift (f : X ⟶ Y) (hf : E.Models f) : Hom E.family Y.A where
  toFun := Quotient.lift (underlying f) fun _ _ h => h.2 _ f hf
  map_smul π q := Quotient.inductionOn q ((underlying f).map_smul π)
  map_fp q := Quotient.inductionOn q (underlying f).map_fp

theorem proj_lift (f : X ⟶ Y) (hf : E.Models f) : E.proj.comp (E.lift f hf) = underlying f := rfl

end Equations
end Silmaril.SSA.HeapLocal.Algebra
