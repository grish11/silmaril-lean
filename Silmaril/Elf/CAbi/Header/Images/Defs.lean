module

public import Silmaril.Elf.CAbi.Header.Wire.Thms

/-! # ELF header carriers

All projections use the same raw image relation and canonical evaluator.
Width and profile classes constrain this evaluator without replacing it.
-/

@[expose] public section
namespace Silmaril.Elf.CAbi.Header

universe u

abbrev Headers (H : Type u) [Image Shaped H] [Blob.Image H] :=
  Silmaril.Header.Images Shaped H

abbrev Specific (H : Type u) [Image Shaped H] [Blob.Image H] [Canon Shaped H] :=
  Silmaril.Header.Specific Shaped H

section
variable {H : Type u} [Image Shaped H] [Blob.Image H] [Canon Shaped H]

abbrev project [Specific H] (h : H) : Shaped := Silmaril.Header.project Shaped h

/-- Common access to all header fields. Use `project` to retain the layout tag. -/
abbrev fields [Specific H] (h : H) : Elf64_Ehdr := (project h).fields

/-- The width-independent numeric record used by the slice reader. Identification
bytes other than OSABI and ABI version are available separately via `fields`. -/
def numeric [Specific H] (h : H) : Formats.ELF.Header :=
  let r := fields h
  ⟨r.e_ident.ei_osabi.toNat, r.e_ident.ei_abiversion.toNat, r.e_type.toNat,
    r.e_machine.toNat, r.e_version.toNat, r.e_entry.toNat, r.e_phoff.toNat,
    r.e_shoff.toNat, r.e_flags.toNat, r.e_ehsize.toNat, r.e_phentsize.toNat,
    r.e_phnum.toNat, r.e_shentsize.toNat, r.e_shnum.toNat, r.e_shstrndx.toNat⟩

end

class SpecificIn (P : Shaped → Prop) (H : Type u) [Image Shaped H] [Blob.Image H]
    [Canon Shaped H] : Prop extends Silmaril.Header.Specific Shaped H where
  satisfies : ∀ h : H, P (canon Shaped h)

abbrev Width (w : Layout) (r : Shaped) := r.layout = w
abbrev AtWidth (P : Shaped → Prop) (w : Layout) (r : Shaped) := P r ∧ Width w r
abbrev AtSysV (P : Shaped → Prop) (r : Shaped) := P r ∧ r.LinuxX86_64SysV
abbrev Specific32 := SpecificIn (Width .elf32)
abbrev Specific64 := SpecificIn (Width .elf64)
abbrev SpecificValid := SpecificIn Shaped.Valid
abbrev SpecificSysV := SpecificIn Shaped.LinuxX86_64SysV

section
variable {H : Type u} [Image Shaped H] [Blob.Image H] [Canon Shaped H]

instance [SpecificSysV H] : Specific64 H where
  satisfies h := (SpecificIn.satisfies (P := Shaped.LinuxX86_64SysV) h).1

def Shaped.get32 : (r : Shaped) → Width .elf32 r → Elf32_Ehdr
  | .elf32 h, _ => h

def project32 [Specific32 H] (h : H) : Elf32_Ehdr :=
  (project h).get32 (SpecificIn.satisfies (P := Width .elf32) h)

def project64 [Specific64 H] (h : H) : Elf64_Ehdr := fields h

end

instance : Image Shaped Shaped := Image.ofFn id
instance : Canon Shaped Shaped := Canon.ofFn id
instance : Specific Shaped := Silmaril.Header.Specific.ofBlobEq fun _ => rfl

instance : Image Shaped Elf32_Ehdr := Image.ofFn Shaped.elf32
instance : Canon Shaped Elf32_Ehdr := Canon.ofFn Shaped.elf32
instance : Blob.Image Elf32_Ehdr := Blob.imageOfBytes (Shaped.bytes ∘ Shaped.elf32)
instance : Blob.Bytes Elf32_Ehdr := Blob.Bytes.ofFn (Shaped.bytes ∘ Shaped.elf32)
instance : Blob.Sized Elf32_Ehdr := Blob.Sized.ofBytes 52 fun h => Shaped.encode_length (.elf32 h)
instance : Specific32 Elf32_Ehdr where
  toSpecific := Silmaril.Header.Specific.ofBlobEq fun _ => rfl
  satisfies := fun _ => rfl

instance : Image Shaped Elf64_Ehdr := Image.ofFn Shaped.elf64
instance : Canon Shaped Elf64_Ehdr := Canon.ofFn Shaped.elf64
instance : Blob.Image Elf64_Ehdr := Blob.imageOfBytes (Shaped.bytes ∘ Shaped.elf64)
instance : Blob.Bytes Elf64_Ehdr := Blob.Bytes.ofFn (Shaped.bytes ∘ Shaped.elf64)
instance : Blob.Sized Elf64_Ehdr := Blob.Sized.ofBytes 64 fun h => Shaped.encode_length (.elf64 h)
instance : Specific64 Elf64_Ehdr where
  toSpecific := Silmaril.Header.Specific.ofBlobEq fun _ => rfl
  satisfies := fun _ => rfl

/-- An exact header, with a predicate that can refer to an external file. -/
structure View (P : Shaped → Prop) where
  raw : Shaped
  property : P raw

variable {P : Shaped → Prop}

instance : Image Shaped (View P) := Image.ofFn View.raw
instance : Canon Shaped (View P) := Canon.ofFn View.raw
instance : Blob.Image (View P) := Blob.imageOfBytes (Shaped.bytes ∘ View.raw)
instance : Blob.Bytes (View P) := Blob.Bytes.ofFn (Shaped.bytes ∘ View.raw)
instance : SpecificIn P (View P) where
  toSpecific := Silmaril.Header.Specific.ofBlobEq fun _ => rfl
  satisfies := View.property

/-- Expose both restrictions of a predicate view without changing its evaluator. -/
instance View.specificLeft {Q : Shaped → Prop} : SpecificIn P (View (fun r => P r ∧ Q r)) where
  satisfies h := h.property.1

instance View.specificRight {Q : Shaped → Prop} : SpecificIn Q (View (fun r => P r ∧ Q r)) where
  satisfies h := h.property.2

/-- Read only the layout tag. Prefer the standard constant measure when a
fixed width is available. Neither path serializes the header. -/
instance (priority := low) View.dynSized : Blob.DynSized (View P) :=
  Blob.DynSized.withLength (fun h => h.raw.layout.size) (fun h => Shaped.encode_length h.raw)

/-- Opt in with a particular width proof. Fixed-width instances are indexed
by the view predicate, so search never has to guess the layout. -/
@[instance_reducible] def View.sized (w : Layout) [SpecificIn (Width w) (View P)] :
    Blob.Sized (View P) :=
  Blob.Sized.ofBytes w.size fun h => (Shaped.encode_length h.raw).trans
    (congrArg Layout.size (SpecificIn.satisfies (P := Width w) h))

instance (w : Layout) : Blob.Sized (View (Width w)) := View.sized w
instance (w : Layout) : Blob.Sized (View (AtWidth P w)) := View.sized w
instance : Blob.Sized (View Shaped.LinuxX86_64SysV) := View.sized .elf64
instance : Blob.Sized (View (AtSysV P)) := View.sized .elf64

abbrev ValidHeader := View Shaped.Valid
abbrev FileHeader (f : Blob) := View (fun r => r.Valid ∧ r.Prefix f)

end Silmaril.Elf.CAbi.Header
