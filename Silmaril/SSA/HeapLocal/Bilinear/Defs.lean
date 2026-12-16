module

public import Silmaril.SSA.HeapLocal.Coequalizer.Thms

/-! # Separately linear maps and their representing algebra -/

@[expose] public section

namespace Silmaril.SSA.HeapLocal.Algebra

open _root_.SSA HeapSlice CategoryTheory
variable {A H : Type} [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H] {b : Bool}
  {U V : Family A H}

/-- Substitute an effectful input and interpret its effects in the target algebra. -/
noncomputable def pull (Z : Alg A H b) (u : Arr b U V) (k : Hom V Z.A) : Hom U Z.A :=
  u.comp ((map b k).comp (act Z))

def LinearLeft (X : Alg A H b) (D : Family A H) (Z : Alg A H b) (f : Hom (tensor X.A D) Z.A) : Prop :=
  (tensorMap (act X) (Hom.id D)).comp f = pull Z (costrength b X.A D) f

def LinearRight (D : Family A H) (Y Z : Alg A H b) (f : Hom (tensor D Y.A) Z.A) : Prop :=
  (tensorMap (Hom.id D) (act Y)).comp f = pull Z (strength b D Y.A) f

def Bilinear (X Y Z : Alg A H b) (f : Hom (tensor X.A Y.A) Z.A) : Prop :=
  LinearLeft X Y.A Z f ∧ LinearRight X.A Y Z f

variable (X Y : Alg A H b)

/-- Form the free algebra on a separating pair. Impose the action law in each argument. -/
noncomputable def tensorEquations : Equations (Free b (tensor X.A Y.A)) where
  rel u v :=
    (∃ p, u = HeapLocal.unit b _ (tensorMap (act X) (Hom.id Y.A) p) ∧ v = costrength b X.A Y.A p) ∨
    (∃ p, u = HeapLocal.unit b _ (tensorMap (Hom.id X.A) (act Y) p) ∧ v = strength b X.A Y.A p)
  fp := by rintro _ _ (⟨p, rfl, rfl⟩ | ⟨p, rfl, rfl⟩) <;> rfl

noncomputable def tensorAlg : Alg A H b := (tensorEquations X Y).quotient

noncomputable def generators : Hom (tensor X.A Y.A) (tensorAlg X Y).A :=
  (HeapLocal.unit b _).comp (tensorEquations X Y).proj

variable {X Y} {Z : Alg A H b}

noncomputable def restrict (f : tensorAlg X Y ⟶ Z) : Hom (tensor X.A Y.A) Z.A :=
  (generators X Y).comp (underlying f)

end Silmaril.SSA.HeapLocal.Algebra
