module

public import Silmaril.SSA.HigherEEC.Structural
public import Silmaril.SSA.HigherEEC.Families
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-! # A structural EEC model from a monad on nominal resource families -/

@[expose] public section

namespace Silmaril.SSA.HigherEEC.Structural

open CategoryTheory Limits
open _root_.SSA.Nom (Nominal)
open HeapSlice (Family Hom)

variable {A W : Type} [Nominal A W] (X : Family A W) {B : Type}

/-- B is an external parameter. Ownership and support reside in the X component. -/
abbrev bundle (B : Type) := tags (fun _ : B => X)
abbrev slot (i : B) := tag (fun _ : B => X) i
abbrev assemble {Y : Family A W} (f : B → Hom X Y) := select (fun _ : B => X) f

theorem bundle_ext {Y : Family A W} {f g : Hom (bundle X B) Y}
    (h : ∀ i, (slot X i).comp f = (slot X i).comp g) : f = g :=
  Hom.ext fun t => congrArg (fun a : Hom X Y => a t.val) (h t.idx)

noncomputable section

variable (T : CategoryTheory.Monad (Family A W))

scoped instance : HasProducts.{0} (Family A W) := familyProducts
scoped instance : HasCoproducts.{0} (Family A W) := familySums
scoped instance : HasProducts.{0} T.Algebra := algebraProducts T
scoped instance [HasCoequalizers T.Algebra] : HasCoproducts.{0} T.Algebra := algebraSums T

/-- Free algebra on tagged resources is the coproduct of copies of the free algebra. -/
def freeColimit (B : Type) :
    IsColimit (Cofan.mk (T.free.obj (bundle X B)) (fun i : B => T.free.map (slot X i))) :=
  letI := T.adj.leftAdjoint_preservesColimits.{0,0}
  isColimitCofanMkObjOfIsColimit T.free _ _ (tagColimit (fun _ : B => X))

variable [HasCoequalizers T.Algebra]

/-- Structural value types live in Set. The stoup holds an actual algebra. -/
abbrev resourceModel := model (T.free.obj X) (⊤_ T.Algebra)

abbrev copies (B : Type) := ∐ fun _ : B => T.free.obj X

def freeCopies (B : Type) : copies X T B ≅ T.free.obj (bundle X B) :=
  (colimit.isColimit _).coconePointUniqueUpToIso (freeColimit X T B)

theorem freeCopies_slot (i : B) :
    Sigma.ι (fun _ : B => T.free.obj X) i ≫ (freeCopies X T B).hom = T.free.map (slot X i) :=
  colimit.comp_coconePointUniqueUpToIso_hom (freeColimit X T B) ⟨i⟩

/-- No heap-local Kleisli arrow with this fixed resource interface is lost. -/
def pointArrow (B : Type) :
    (T.free.obj X ⟶ copies X T B) ≃ Hom X (T.obj (bundle X B)) :=
  (freeCopies X T B).homToEquiv.trans (T.adj.homEquiv X _)

/-- A single Kleisli arrow on a tagged input records the entire family. -/
def arrows (Γ B : Type) :
    (resourceModel X T).Kd.Hom Γ B ≃ Hom (bundle X Γ) (T.obj (bundle X B)) where
  toFun f := assemble X (fun j => pointArrow X T B (f j))
  invFun g := ↾fun j => (pointArrow X T B).symm ((slot X j).comp g)
  left_inv f := _root_.SSA.TypeModel.hom_ext' fun j => (pointArrow X T B).symm_apply_apply (f j)
  right_inv g := bundle_ext X fun j => (pointArrow X T B).apply_symm_apply ((slot X j).comp g)

theorem arrow_slot {Γ : Type} (f : (resourceModel X T).Kd.Hom Γ B) (i : Γ) :
    (slot X i).comp (arrows X T Γ B f) = pointArrow X T B (f i) := rfl

end
end Silmaril.SSA.HigherEEC.Structural
