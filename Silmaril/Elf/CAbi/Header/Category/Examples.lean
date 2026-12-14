module

import Silmaril.Elf.CAbi.Header.Category.Thms

namespace Silmaril.Elf.CAbi.Header

open CategoryTheory
open Silmaril.Header (SpecificObj ImagesObj)

-- Six bytes suffice even when no full header is available.
private def probeTags (cls data : UInt8) : Option (ByteOrder × Nat) :=
  (probe? ⟨#[0x7f, 0x45, 0x4c, 0x46, cls, data]⟩).map fun fmt => (fmt.order, fmt.size)

example : probeTags 1 1 = some (.little, 52) := by decide +kernel
example : probeTags 1 2 = some (.big, 52) := by decide +kernel
example : probeTags 2 1 = some (.little, 64) := by decide +kernel
example : probeTags 2 2 = some (.big, 64) := by decide +kernel
example : probeTags 0 1 = none ∧ probeTags 2 0xff = none := by decide +kernel
example : probe? ⟨#[0x7f, 0x45, 0x4c, 0x46, 2]⟩ = none := by decide +kernel
example : probe? ⟨#[0x00, 0x45, 0x4c, 0x46, 2, 1]⟩ = none := by decide +kernel

private def small : Elf32_Ehdr :=
  ⟨⟨0x7f, 0x45, 0x4c, 0x46, 1, 2, 1, 0, 0, 0xa5, 0, 0, 0, 0, 0, 0x5a⟩,
    ET_REL, EM_386, 1, 0xabcdef01, 0, 0, 0, 52, 0, 0, 0, 0, 0⟩

example : (project small).Valid ∧ project32 small = small := by decide +kernel
example : (project small).encode.take 28 =
    [0x7f, 0x45, 0x4c, 0x46, 1, 2, 1, 0, 0, 0xa5, 0, 0, 0, 0, 0, 0x5a,
     0, 1, 0, 3, 0, 0, 0, 1, 0xab, 0xcd, 0xef, 1] := by decide +kernel

-- An untrusted class byte cannot narrow the explicitly chosen ELF64 layout.
private def wide : Elf64_Ehdr :=
  { fields small with e_entry := 0x123456789abcdef0, e_ehsize := 64 }

example : ¬(project wide).Recognized ∧ (Blob.bytes wide).size = 64 := by decide +kernel
example : ((project wide).encode.drop 24).take 8 =
    [0x12, 0x34, 0x56, 0x78, 0x9a, 0xbc, 0xde, 0xf0] := by decide +kernel

private def badOrder : Elf32_Ehdr := { small with e_ident.ei_data := 0xff }

example : ¬(project badOrder).Recognized ∧ (project badOrder).encode[5]? = some 0xff ∧
    ((project badOrder).encode.drop 24).take 4 = [1, 0xef, 0xcd, 0xab] := by decide +kernel

-- One byte string really can have both shaped prefixes. Exact images differ.
private def narrow : Elf32_Ehdr := { small with e_entry := 0, e_ehsize := 0 }
private def long : Elf64_Ehdr := fields narrow

example : (project narrow).Prefix (Blob.toBlob long) ∧
    (project long).Prefix (Blob.toBlob long) ∧ Blob.toBlob narrow ≠ Blob.toBlob long := by
  rw [Shaped.prefix_iff, Shaped.prefix_iff, Blob.toBlob_eq_ofBytes long, Blob.toBlob_eq_ofBytes narrow]
  simp
  decide +kernel

universe u
variable {H : Type u} [Image Shaped H] [Blob.Image H]

example [Headers H] (h : H) (hb : Blob.HasImage h) : HasImage Shaped h :=
  (Silmaril.Header.Images.hasImage_iff h).mpr hb

example [Canon Shaped H] [Specific32 H] (h : H) : CanonImage h (Shaped.elf32 (project32 h)) := by
  rw [project32_eq]
  exact Silmaril.Header.Specific.image h

example : Specific.All32 := Specific.ofWidth .elf32 Elf32_Ehdr
example : Specific.All64 := Specific.ofWidth .elf64 Elf64_Ehdr

-- This includes the terminal carriers for both AnyShape and Shaped.Valid.
example (P : Shaped → Prop) (h : (Specific.view (AtWidth P .elf32)).obj.carrier) :
    Shaped.elf32 (project32 h) = project h := project32_eq h

example (P : Shaped → Prop) (h : (Specific.view (AtWidth P .elf64)).obj.carrier) :
    Shaped.elf64 (project64 h) = project h := project64_eq h

example (h : (Specific.view (AtSysV Shaped.Valid)).obj.carrier) :
    Shaped.elf64 (project64 h) = project h := project64_eq h

example : Specific.ofValidSysV (Specific.view (AtSysV Shaped.Valid)).obj.carrier =
    Specific.view (AtSysV Shaped.Valid) := rfl

-- A validity proof alone admits both lengths, even in one carrier.
private def validSmall : ValidHeader := ⟨.elf32 small, by decide +kernel⟩
private def validWide : ValidHeader :=
  ⟨.elf64 { wide with e_ident.ei_class := ELFCLASS64 }, by decide +kernel⟩

example : Blob.byteLength validSmall = 52 ∧ Blob.byteLength validWide = 64 := by decide +kernel
example : True := by
  fail_if_success have : Blob.Sized Shaped := inferInstance
  fail_if_success have : Blob.Sized ValidHeader := inferInstance
  trivial

example (h : ValidHeader) : Blob.byteLength h = h.raw.layout.size := View.byteLength_eq h
example (P : Shaped → Prop) (h : (Specific.view (AtWidth P .elf32)).obj.carrier) :
    Blob.HasLen h 52 := Blob.hasLen_width h
example (P : Shaped → Prop) (h : (Specific.view (AtWidth P .elf64)).obj.carrier) :
    Blob.HasLen h 64 := Blob.hasLen_width h
example (P : Shaped → Prop) (h : (Specific.view (AtSysV P)).obj.carrier) :
    Blob.HasLen h 64 := Blob.hasLen_width h

example : Cat.of Specific.Valid32 ≅
    Cat.of (SpecificObj.satisfies Shaped Shaped.Valid (Width .elf32)).FullSubcategory :=
  Specific.widthIso Shaped.Valid .elf32

example (m : Silmaril.Header.Mode) : Cat.of (Headers.AllSysV m) ≅
    Cat.of (ImagesObj.satisfies Shaped m (AtWidth AnyShape .elf64) Shaped.SystemVTarget).FullSubcategory :=
  Headers.sysVIso m AnyShape

example (m : Silmaril.Header.Mode) :
    Specific.fromSysV Shaped.Valid ⋙ Specific.fromWidth Shaped.Valid .elf64 ⋙
      Specific.fromValid ⋙ toHeaders m AnyShape =
    toHeaders m (AtSysV Shaped.Valid) ⋙ Headers.fromValidSysV m ⋙
      Headers.fromSysV m AnyShape ⋙ Headers.fromWidth m AnyShape .elf64 := rfl

private def choices : Headers.All .exact :=
  ImagesObj.ofRel Shaped .exact Bool (fun b r => b = true ∧ (r = project small ∨ r = project wide))
    AnyShape fun _ _ _ => trivial

example : choices.obj.mem true (project small) ∧ choices.obj.mem true (project wide) ∧
    ¬choices.obj.mem false (project wide) :=
  ⟨⟨rfl, Or.inl rfl⟩, ⟨rfl, Or.inr rfl⟩, fun h => Bool.noConfusion h.1⟩

end Silmaril.Elf.CAbi.Header
