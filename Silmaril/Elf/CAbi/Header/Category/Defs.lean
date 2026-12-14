module

public import Silmaril.Elf.CAbi.Header.Images.Thms
public import Silmaril.Prelude.Header.Category.Thms

/-! # Categories of ELF main headers

Use the same tagged raw type everywhere. Restrictions on sets apply to every
member. A carrier with no images meets every restriction.
-/

@[expose] public section
namespace Silmaril.Elf.CAbi.Header

open CategoryTheory
open Silmaril.Header (SpecificObj ImagesObj Mode)

abbrev AnyShape (_ : Shaped) : Prop := True
abbrev AtWidth (P : Shaped → Prop) (w : Layout) (r : Shaped) := P r ∧ Width w r
abbrev AtSysV (P : Shaped → Prop) (r : Shaped) := P r ∧ r.LinuxX86_64SysV

variable {P Q : Shaped → Prop}

theorem widthSubset (w : Layout) : ∀ r, AtWidth P w r → P r := fun _ h => h.1

theorem sysVSubset : ∀ r, AtSysV P r → AtWidth P .elf64 r := fun _ h => ⟨h.1, h.2.1⟩

theorem validSubset : ∀ r, r.Valid → AnyShape r := fun _ _ => trivial

theorem widthMono (w : Layout) (e : ∀ r, P r → Q r) :
    ∀ r, AtWidth P w r → AtWidth Q w r := fun r h => ⟨e r h.1, h.2⟩

theorem sysVMono (e : ∀ r, P r → Q r) :
    ∀ r, AtSysV P r → AtSysV Q r := fun r h => ⟨e r h.1, h.2⟩

theorem sysV_iff (r : Shaped) : AtSysV P r ↔ AtWidth P .elf64 r ∧ r.SystemVTarget :=
  and_assoc.symm

namespace Specific

abbrev Obj (P : Shaped → Prop) := SpecificObj Shaped P
abbrev All := Obj AnyShape
abbrev Valid := Obj Shaped.Valid
abbrev All32 := Obj (AtWidth AnyShape .elf32)
abbrev Valid32 := Obj (AtWidth Shaped.Valid .elf32)
abbrev All64 := Obj (AtWidth AnyShape .elf64)
abbrev Valid64 := Obj (AtWidth Shaped.Valid .elf64)
abbrev AllSysV := Obj (AtSysV AnyShape)
abbrev ValidSysV := Obj (AtSysV Shaped.Valid)

abbrev inclusion (e : ∀ r, P r → Q r) : Obj P ⥤ Obj Q := SpecificObj.inclusion e
abbrev fromWidth (P) (w) := inclusion (widthSubset (P := P) w)
abbrev fromSysV (P) := inclusion (sysVSubset (P := P))
abbrev fromValid : Valid ⥤ All := inclusion validSubset
abbrev fromValidWidth (w) := inclusion (widthMono w validSubset)
abbrev fromValidSysV : ValidSysV ⥤ AllSysV := inclusion (sysVMono validSubset)

/-- Keep the terminal carrier reducible to `View P` for field getter instance search. -/
abbrev view (P : Shaped → Prop) : Obj P := ⟨⟨View P⟩, View.property⟩

def ofWidth (w : Layout) (H : Type) [Image Shaped H] [Blob.Image H] [Canon Shaped H]
    [SpecificIn (Width w) H] : Obj (AtWidth AnyShape w) :=
  SpecificObj.of Shaped H _ fun h => ⟨trivial, SpecificIn.satisfies (P := Width w) h⟩

def ofValidSysV (H : Type) [Image Shaped H] [Blob.Image H] [Canon Shaped H]
    [SpecificValid H] [SpecificSysV H] : ValidSysV :=
  SpecificObj.of Shaped H _ fun h =>
    ⟨SpecificIn.satisfies (P := Shaped.Valid) h, SpecificIn.satisfies (P := Shaped.LinuxX86_64SysV) h⟩

end Specific

namespace Headers

abbrev Obj (m : Mode) (P : Shaped → Prop) := ImagesObj Shaped m P
abbrev All (m) := Obj m AnyShape
abbrev Valid (m) := Obj m Shaped.Valid
abbrev All32 (m) := Obj m (AtWidth AnyShape .elf32)
abbrev Valid32 (m) := Obj m (AtWidth Shaped.Valid .elf32)
abbrev All64 (m) := Obj m (AtWidth AnyShape .elf64)
abbrev Valid64 (m) := Obj m (AtWidth Shaped.Valid .elf64)
abbrev AllSysV (m) := Obj m (AtSysV AnyShape)
abbrev ValidSysV (m) := Obj m (AtSysV Shaped.Valid)

abbrev inclusion (m) (e : ∀ r, P r → Q r) : Obj m P ⥤ Obj m Q := ImagesObj.inclusion e
abbrev fromWidth (m) (P) (w) := inclusion m (widthSubset (P := P) w)
abbrev fromSysV (m) (P) := inclusion m (sysVSubset (P := P))
abbrev fromValid (m) : Valid m ⥤ All m := inclusion m validSubset
abbrev fromValidWidth (m) (w) := inclusion m (widthMono w validSubset)
abbrev fromValidSysV (m) : ValidSysV m ⥤ AllSysV m := inclusion m (sysVMono validSubset)

end Headers

abbrev toHeaders (m) (P) : Specific.Obj P ⥤ Headers.Obj m P := SpecificObj.toImages m

end Silmaril.Elf.CAbi.Header
