module

public import Silmaril.Prelude.Header.Thms
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Types.Basic

/-! # Categories of whole-header interpretations

An object bundles the particular image instances being certified. Morphisms are forward
functions in every mode. Predicates restrict objects, leaving the hom types unchanged.
-/

@[expose] public section

namespace Silmaril.Header

open CategoryTheory

universe u

inductive Mode where
  | preserve
  | reflect
  | exact

/-- Compare membership at the source and the mapped point, in that order. -/
def Mode.rel : Mode → Prop → Prop → Prop
  | .preserve, a, b => a → b
  | .reflect, a, b => b → a
  | .exact, a, b => a ↔ b

theorem Mode.ofIff (m : Mode) {a b : Prop} (h : a ↔ b) : m.rel a b := by
  cases m <;> first | exact h.mp | exact h.mpr | exact h

theorem Mode.trans (m : Mode) {a b c : Prop} (f : m.rel a b) (g : m.rel b c) :
    m.rel a c := by
  cases m <;> first | exact fun h => g (f h) | exact fun h => f (g h) | exact Iff.trans f g

variable (R : Type u) [Blob.Image R] [Blob.Canon R] [Faithful R]

structure ImagesBundle (mode : Mode) where
  carrier : Type u
  [rawImage : Image R carrier]
  [blobImage : Blob.Image carrier]
  [law : Images R carrier]

structure SpecificBundle where
  carrier : Type u
  [rawImage : Image R carrier]
  [blobImage : Blob.Image carrier]
  [evaluator : Canon R carrier]
  [law : Specific R carrier]

variable {R} {m : Mode}

namespace ImagesBundle

abbrev mem (X : ImagesBundle R m) := X.rawImage.IsImage

@[ext] structure Hom (X Y : ImagesBundle R m) where
  fn : X.carrier → Y.carrier
  respects : ∀ x r, m.rel (X.mem x r) (Y.mem (fn x) r)

instance : Category (ImagesBundle R m) where
  Hom := Hom
  id _ := ⟨id, fun _ _ => m.ofIff Iff.rfl⟩
  comp f g := ⟨g.fn ∘ f.fn, fun x r => m.trans (f.respects x r) (g.respects (f.fn x) r)⟩

/-- Empty images satisfy every predicate. -/
def within (P : R → Prop) : ObjectProperty (ImagesBundle R m) :=
  fun X => ∀ x r, X.mem x r → P r

end ImagesBundle

namespace SpecificBundle

abbrev value (X : SpecificBundle R) := X.evaluator.value

@[ext] structure Hom (X Y : SpecificBundle R) where
  fn : X.carrier → Y.carrier
  respects : ∀ x, Y.value (fn x) = X.value x

instance : Category (SpecificBundle R) where
  Hom := Hom
  id _ := ⟨id, fun _ => rfl⟩
  comp f g := ⟨g.fn ∘ f.fn, fun x => (g.respects (f.fn x)).trans (f.respects x)⟩

def within (P : R → Prop) : ObjectProperty (SpecificBundle R) :=
  fun X => ∀ x, P (X.value x)

end SpecificBundle

variable (R)

abbrev ImagesObj (mode : Mode) (P : R → Prop := fun _ => True) :=
  (ImagesBundle.within (m := mode) P).FullSubcategory

abbrev SpecificObj (P : R → Prop := fun _ => True) :=
  (SpecificBundle.within P).FullSubcategory

namespace ImagesObj

def of (mode : Mode) (H : Type u) [Image R H] [Blob.Image H] [Images R H]
    (P : R → Prop) (ok : ∀ (h : H) (r : R), IsImage h r → P r) : ImagesObj R mode P :=
  ⟨⟨H⟩, ok⟩

/-- Build a new bundled interpretation from a relation, without registering instances. -/
def ofRel (mode : Mode) (H : Type u) (A : H → R → Prop)
    (P : R → Prop) (ok : ∀ h r, A h r → P r) : ImagesObj R mode P :=
  letI : Image R H := ⟨A⟩
  letI : Blob.Image H := ⟨fun h b => ∃ r, A h r ∧ Blob.IsImage r b⟩
  letI : Images R H := ⟨fun _ _ => Iff.rfl⟩
  of R mode H P ok

variable {R} {P Q : R → Prop}

abbrev inclusion (h : ∀ r, P r → Q r) : ImagesObj R m P ⥤ ImagesObj R m Q :=
  ObjectProperty.ιOfLE (fun _ ok x r hr => h r (ok x r hr))

def forget : ImagesObj R m P ⥤ Type u where
  obj X := X.obj.carrier
  map f := TypeCat.ofHom f.hom.fn

end ImagesObj

namespace SpecificObj

def of (H : Type u) [Image R H] [Blob.Image H] [Canon R H] [Specific R H]
    (P : R → Prop) (ok : ∀ h : H, P (project R h)) : SpecificObj R P :=
  ⟨⟨H⟩, ok⟩

/-- Pull back the raw encoding along a projection, locally to this object. -/
def ofFn (H : Type u) (f : H → R) (P : R → Prop) (ok : ∀ h, P (f h)) : SpecificObj R P :=
  letI : Image R H := Image.ofFn f
  letI : Canon R H := Canon.ofFn f
  letI : Blob.Image H := Image.ofFn (Blob.toBlob ∘ f)
  letI : Blob.Canon H := Canon.ofFn (Blob.toBlob ∘ f)
  letI : Specific R H := Specific.ofBlobEq fun _ => rfl
  of R H P ok

/-- Reuse the raw type's own blob interpretation. -/
def raw : SpecificObj R :=
  letI : Image R R := Image.ofFn id
  letI : Canon R R := Canon.ofFn id
  letI : Specific R R := Specific.ofBlobEq fun _ => rfl
  of R R _ fun _ => trivial

def restricted (P : R → Prop) : SpecificObj R P :=
  ofFn R {r // P r} Subtype.val P Subtype.property

variable {R} {P Q : R → Prop}

abbrev inclusion (h : ∀ r, P r → Q r) : SpecificObj R P ⥤ SpecificObj R Q :=
  ObjectProperty.ιOfLE (fun _ ok x => h _ (ok x))

def forget : SpecificObj R P ⥤ Type u where
  obj X := X.obj.carrier
  map f := TypeCat.ofHom f.hom.fn

end SpecificObj
end Silmaril.Header
