module

public import Silmaril.SSA.HeapLocal.Bilinear.Defs

public section

namespace Silmaril.SSA.HeapLocal.Algebra.Proofs

open _root_.SSA HeapSlice CategoryTheory
variable {A H : Type} [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H] {b : Bool}
  {X Y Z : Alg A H b}

theorem models_bilinear (k : Hom (tensor X.A Y.A) Z.A) :
    (tensorEquations X Y).Models (fold (X := Z) k) ↔ Bilinear X Y Z k := by
  let f := underlying (fold (X := Z) k)
  have hu (p : tensor X.A Y.A) : f (HeapLocal.unit b _ p) = k p := app_eq (unit_fold k) p
  have he (w : T b (tensor X.A Y.A)) : f w = act Z (map b k w) := app_eq (fold_arrow k) w
  constructor
  · intro h
    refine ⟨Hom.ext fun p => ?_, Hom.ext fun p => ?_⟩
    · exact (hu _).symm.trans ((h _ _ (.inl ⟨p, rfl, rfl⟩)).trans (he _))
    · exact (hu _).symm.trans ((h _ _ (.inr ⟨p, rfl, rfl⟩)).trans (he _))
  · rintro ⟨l, r⟩ _ _ (⟨p, rfl, rfl⟩ | ⟨p, rfl, rfl⟩)
    · exact (hu _).trans ((app_eq l p).trans (he _).symm)
    · exact (hu _).trans ((app_eq r p).trans (he _).symm)

theorem restrict_bilinear (f : tensorAlg X Y ⟶ Z) : Bilinear X Y Z (restrict f) := by
  apply (models_bilinear _).mp
  let E := tensorEquations X Y
  have he : fold (X := Z) (restrict f) = E.projection ≫ f := fold_unique (E.projection ≫ f)
  rw [he]
  exact fun _ _ h => congrArg (underlying f) (E.projection_models _ _ h)

theorem tensor_ext {f g : tensorAlg X Y ⟶ Z} (h : restrict f = restrict g) : f = g := by
  apply (tensorEquations X Y).ext
  let q := (tensorEquations X Y).projection
  exact (fold_unique (q ≫ f)).symm.trans ((congrArg (fold (X := Z)) h).trans (fold_unique (q ≫ g)))

end Silmaril.SSA.HeapLocal.Algebra.Proofs
