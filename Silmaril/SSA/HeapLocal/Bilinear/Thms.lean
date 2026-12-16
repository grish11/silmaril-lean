module

public import Silmaril.SSA.HeapLocal.Bilinear.Defs

import Silmaril.Proofs.SSA.HeapLocal.Bilinear

@[expose] public section

namespace Silmaril.SSA.HeapLocal.Algebra

open _root_.SSA HeapSlice CategoryTheory
variable {A H : Type} [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H] {b : Bool}
  {X Y Z : Alg A H b}

theorem models_bilinear (k : Hom (tensor X.A Y.A) Z.A) :
    (tensorEquations X Y).Models (fold (X := Z) k) ↔ Bilinear X Y Z k :=
  Proofs.models_bilinear k

theorem restrict_bilinear (f : tensorAlg X Y ⟶ Z) : Bilinear X Y Z (restrict f) :=
  Proofs.restrict_bilinear f

theorem tensor_ext {f g : tensorAlg X Y ⟶ Z} (h : restrict f = restrict g) : f = g :=
  Proofs.tensor_ext h

theorem generators_bilinear (X Y : Alg A H b) : Bilinear X Y (tensorAlg X Y) (generators X Y) :=
  restrict_bilinear (𝟙 (tensorAlg X Y))

noncomputable def tensorDesc {k : Hom (tensor X.A Y.A) Z.A} (h : Bilinear X Y Z k) :
    tensorAlg X Y ⟶ Z :=
  (tensorEquations X Y).desc (fold k) ((models_bilinear k).mpr h)

theorem tensor_fac {k : Hom (tensor X.A Y.A) Z.A} (h : Bilinear X Y Z k) :
    restrict (tensorDesc h) = k :=
  (congrArg (fun f : Free b (tensor X.A Y.A) ⟶ Z => (HeapLocal.unit b (tensor X.A Y.A)).comp (underlying f))
    ((tensorEquations X Y).fac (fold k) ((models_bilinear k).mpr h))).trans (unit_fold (X := Z) k)

/-- Universal property of the separating tensor of algebras. -/
noncomputable def bilinearEquiv (X Y Z : Alg A H b) :
    (tensorAlg X Y ⟶ Z) ≃ {k : Hom (tensor X.A Y.A) Z.A // Bilinear X Y Z k} where
  toFun f := ⟨restrict f, restrict_bilinear f⟩
  invFun k := tensorDesc k.2
  left_inv f := tensor_ext (tensor_fac (restrict_bilinear f))
  right_inv k := Subtype.ext (tensor_fac k.2)

end Silmaril.SSA.HeapLocal.Algebra
