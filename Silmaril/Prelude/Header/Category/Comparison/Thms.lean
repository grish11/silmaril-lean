module

public import Silmaril.Prelude.Header.Category.Defs

/-! # Comparisons of specific and relational morphisms -/

@[expose] public section

namespace Silmaril.Header

open CategoryTheory

universe u
variable {R : Type u} [Blob.Image R] [Blob.Canon R] [Faithful R]
variable {P Q : R → Prop}

namespace ImagesObj

/-- Weaken pointwise equality to either inclusion, keeping both relations. -/
def weaken (m : Mode) : ImagesObj R .exact P ⥤ ImagesObj R m P where
  obj X := ⟨{ X.obj with }, X.property⟩
  map f := ObjectProperty.homMk ⟨f.hom.fn, fun x r => m.ofIff (f.hom.respects x r)⟩

theorem weaken_exact : weaken .exact = 𝟭 (ImagesObj R .exact P) := rfl

theorem weaken_forget (m : Mode) : weaken (P := P) m ⋙ forget = forget := rfl

theorem weaken_inclusion (m : Mode) (h : ∀ r, P r → Q r) :
    weaken m ⋙ inclusion h = inclusion h ⋙ weaken m := rfl

end ImagesObj

namespace SpecificObj

/-- Forget only the evaluator, retaining the original raw and blob interpretations. -/
def asImages (m : Mode) (X : SpecificObj R P) : ImagesObj R m P :=
  ⟨@ImagesBundle.mk R _ _ _ m X.obj.carrier X.obj.rawImage X.obj.blobImage X.obj.law.toImages,
   fun x r hr => (X.obj.evaluator.spec x r).mp hr ▸ X.property x⟩

theorem respects_iff {X Y : SpecificObj R P} (f : X.obj.carrier → Y.obj.carrier) (x) :
    Y.obj.value (f x) = X.obj.value x ↔
      ∀ r, X.obj.rawImage.IsImage x r ↔ Y.obj.rawImage.IsImage (f x) r := by
  simp only [X.obj.evaluator.spec, Y.obj.evaluator.spec]
  exact ⟨fun e _ => ⟨fun k => k.trans e.symm, fun k => k.trans e⟩, fun h => (h _).2 rfl⟩

def toImages (m : Mode) : SpecificObj R P ⥤ ImagesObj R m P where
  obj := asImages m
  map f := ObjectProperty.homMk ⟨f.hom.fn, fun x r =>
    m.ofIff ((respects_iff f.hom.fn x).mp (f.hom.respects x) r)⟩

theorem toImages_forget (m : Mode) :
    toImages (P := P) m ⋙ ImagesObj.forget = forget := rfl

theorem toImages_inclusion (m : Mode) (h : ∀ r, P r → Q r) :
    toImages m ⋙ ImagesObj.inclusion h = inclusion h ⋙ toImages m := rfl

theorem toImages_weaken (m : Mode) :
    toImages (P := P) .exact ⋙ ImagesObj.weaken m = toImages m := rfl

end SpecificObj
end Silmaril.Header
