module

public import Silmaril.Formats.Sqlite.File.Header.Blob.Thms
public import Silmaril.Prelude.Header.Category.Thms

/-! # Categories of SQLite database headers

The predicate on raw headers defaults to all 100-byte strings. `Raw.Valid`
restricts it to admission by the file header parser. These categories bundle
whole-header carriers, independently of files that happen to match a prefix.
-/

@[expose] public section
namespace Silmaril.Formats.Sqlite.File.Header

open CategoryTheory CategoryTheory.Limits
open Silmaril.Header (Mode)

abbrev SpecificObj (P : Raw → Prop := fun _ => True) := Silmaril.Header.SpecificObj Raw P
abbrev ImagesObj (m : Mode) (P : Raw → Prop := fun _ => True) := Silmaril.Header.ImagesObj Raw m P

abbrev ValidSpecificObj := SpecificObj Raw.Valid
abbrev ValidImagesObj (m : Mode) := ImagesObj m Raw.Valid

/-- An accepted raw header determines all interpreted fields. -/
def Raw.Validated.equivValid : Raw.Validated ≃ {r : Raw // r.Valid} where
  toFun h := ⟨h.raw, h.valid⟩
  invFun r := .ofValid r.val r.property
  left_inv _ := Raw.Validated.ext rfl
  right_inv _ := rfl

namespace SpecificObj

abbrev raw : SpecificObj := Silmaril.Header.SpecificObj.raw Raw
def validated : ValidSpecificObj :=
  Silmaril.Header.SpecificObj.of Raw Raw.Validated Raw.Valid Raw.Validated.valid

abbrev rawTerminal : IsTerminal raw := Silmaril.Header.SpecificObj.rawTerminal Raw

/-- The actual retained bytes and parsed fields are terminal in the valid category. -/
def validatedTerminal : IsTerminal validated :=
  Silmaril.Header.SpecificObj.terminalOfEquiv Raw Raw.Valid validated Raw.Validated.equivValid
    (fun _ => rfl)

abbrev validInclusion : ValidSpecificObj ⥤ SpecificObj :=
  Silmaril.Header.SpecificObj.inclusion (fun _ _ => trivial)

def validIso : Cat.of ValidSpecificObj ≅
    Cat.of (Silmaril.Header.SpecificObj.satisfies Raw (fun _ => True) Raw.Valid).FullSubcategory :=
  Silmaril.Header.SpecificObj.restrictionIso Raw _ _ _ (fun _ => ⟨fun h => ⟨trivial, h⟩, And.right⟩)

abbrev toImages (m : Mode) {P : Raw → Prop} : SpecificObj P ⥤ ImagesObj m P :=
  Silmaril.Header.SpecificObj.toImages m

/-- Forgetting validity sends each accepted header to its original bytes. -/
theorem toRaw_validated (h : Raw.Validated) :
    (rawTerminal.from (validInclusion.obj validated)).hom.fn h = h.raw := rfl

theorem valid_toRaw (X : ValidSpecificObj) :
    validInclusion.map (validatedTerminal.from X) ≫ rawTerminal.from (validInclusion.obj validated) =
      rawTerminal.from (validInclusion.obj X) := rawTerminal.hom_ext _ _

theorem validIso_inclusion :
    validIso.hom.toFunctor ⋙ (Silmaril.Header.SpecificObj.satisfies Raw (fun _ => True) Raw.Valid).ι =
      validInclusion := rfl

theorem map_prefix {P : Raw → Prop} {X Y : SpecificObj P} (f : X ⟶ Y)
    {S : Type _} [Blob.Image S] (s : S) (x : X.obj.carrier) :
    Blob.SQLiteHeader s (Y.obj.value (f.hom.fn x)) ↔ Blob.SQLiteHeader s (X.obj.value x) := by
  rw [f.hom.respects x]

end SpecificObj

namespace ImagesObj

abbrev validInclusion (m : Mode) : ValidImagesObj m ⥤ ImagesObj m :=
  Silmaril.Header.ImagesObj.inclusion (fun _ _ => trivial)

def validIso (m : Mode) : Cat.of (ValidImagesObj m) ≅
    Cat.of (Silmaril.Header.ImagesObj.satisfies Raw m (fun _ => True) Raw.Valid).FullSubcategory :=
  Silmaril.Header.ImagesObj.restrictionIso Raw m _ _ _ (fun _ => ⟨fun h => ⟨trivial, h⟩, And.right⟩)

abbrev fullTerminal (P : Raw → Prop := fun _ => True) :=
  Silmaril.Header.ImagesObj.fullTerminal Raw P

abbrev emptyTerminal (P : Raw → Prop := fun _ => True) :=
  Silmaril.Header.ImagesObj.emptyTerminal Raw P

abbrev subsetsTerminal (P : Raw → Prop := fun _ => True) :=
  Silmaril.Header.ImagesObj.subsetsTerminal Raw P

theorem validIso_inclusion (m : Mode) :
    (validIso m).hom.toFunctor ⋙ (Silmaril.Header.ImagesObj.satisfies Raw m (fun _ => True) Raw.Valid).ι =
      validInclusion m := rfl

variable {m : Mode} {P : Raw → Prop} {S : Type _} [Blob.Image S]

/-- Use the target relation stored in the bundle, even if another instance is in scope. -/
abbrev Matches (X : ImagesObj m P) (s : S) (x : X.obj.carrier) :=
  @Blob.SQLiteHeader S _ _ X.obj.rawImage s x

theorem map_prefix {X Y : ImagesObj m P} (f : X ⟶ Y) (s : S) (x : X.obj.carrier) :
    m.rel (Matches X s x) (Matches Y s (f.hom.fn x)) := by
  let _ := X.obj.rawImage
  let _ := Y.obj.rawImage
  cases m <;> first | exact Blob.SQLiteHeader.mono (f.hom.respects x) |
    exact ⟨Blob.SQLiteHeader.mono (fun r => (f.hom.respects x r).1),
           Blob.SQLiteHeader.mono (fun r => (f.hom.respects x r).2)⟩

end ImagesObj

theorem valid_toImages (m : Mode) :
    SpecificObj.validInclusion ⋙ SpecificObj.toImages m =
      SpecificObj.toImages m ⋙ ImagesObj.validInclusion m := rfl

end Silmaril.Formats.Sqlite.File.Header
