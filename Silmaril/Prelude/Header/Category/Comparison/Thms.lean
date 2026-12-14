module

public import Silmaril.Prelude.Header.Category.Defs

/-! # Comparisons of specific and relational morphisms -/

@[expose] public section

namespace Silmaril.Header

open CategoryTheory

universe u
variable {R : Type u} [Blob.Image R] [Blob.Canon R] [Faithful R]
variable {P Q : R → Prop}

theorem Mode.singleton (m : Mode) {α : Type u} {a b : α}
    (h : ∀ r, m.rel (r = a) (r = b)) : b = a := by
  cases m <;> first | exact (h a rfl).symm | exact h b rfl | exact (h b).2 rfl

/-- Raw and byte morphism conditions coincide in all three modes. -/
theorem Mode.blob_iff (m : Mode) {X Y : Type u} [Image R X] [Blob.Image X] [Images R X]
    [Image R Y] [Blob.Image Y] [Images R Y] (x : X) (y : Y) :
    (∀ r : R, m.rel (IsImage x r) (IsImage y r)) ↔
      (∀ b, m.rel (Blob.IsImage x b) (Blob.IsImage y b)) := by
  cases m <;> first
    | exact Images.inclusion_iff x y | exact Images.inclusion_iff y x | exact Images.imageEq_iff x y

theorem ImagesBundle.Hom.blobs {m : Mode} {X Y : ImagesBundle R m} (f : X.Hom Y)
    (x : X.carrier) (b : Blob) : m.rel (X.blobImage.IsImage x b) (Y.blobImage.IsImage (f.fn x) b) :=
  (@Mode.blob_iff R _ _ _ m _ _ X.rawImage X.blobImage X.law Y.rawImage Y.blobImage Y.law
    x (f.fn x)).1 (f.respects x) b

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
  ⟨{ carrier := X.obj.carrier, rawImage := X.obj.rawImage, blobImage := X.obj.blobImage,
     law := X.obj.law.toImages },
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

/-- Between singleton-valued carriers, either inclusion already determines the projection. -/
theorem preservesValue {m : Mode} {X Y : SpecificObj R P}
    (f : asImages m X ⟶ asImages m Y) (x) : Y.obj.value (f.hom.fn x) = X.obj.value x :=
  m.singleton fun r => m.trans (m.ofIff (X.obj.evaluator.spec x r).symm)
    (m.trans (f.hom.respects x r) (m.ofIff (Y.obj.evaluator.spec _ r)))

def fullyFaithfulToImages (m : Mode) : (toImages (P := P) m).FullyFaithful where
  preimage f := ObjectProperty.homMk ⟨f.hom.fn, preservesValue f⟩
  map_preimage _ := rfl
  preimage_map _ := rfl

theorem toImages_forget (m : Mode) :
    toImages (P := P) m ⋙ ImagesObj.forget = forget := rfl

theorem toImages_inclusion (m : Mode) (h : ∀ r, P r → Q r) :
    toImages m ⋙ ImagesObj.inclusion h = inclusion h ⋙ toImages m := rfl

theorem toImages_weaken (m : Mode) :
    toImages (P := P) .exact ⋙ ImagesObj.weaken m = toImages m := rfl

end SpecificObj
end Silmaril.Header
