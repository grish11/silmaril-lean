module

public import SqliteBlob
public import Silmaril.Elf.CAbi.Header.Category.Thms

/-! The main ELF header of the pinned Linux amd64 shared object. The existing
whole-file blob relation stays on `file`. Only `MainHeader` denotes 64 bytes. -/

@[expose] public section
namespace Generated.LeanHdd.SqliteS4096

open Silmaril Silmaril.Elf.CAbi.Header

set_option maxRecDepth 20000

def expected : Elf64_Ehdr where
  e_ident := ⟨0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  e_type := ET_DYN
  e_machine := EM_X86_64
  e_version := 1
  e_entry := 0
  e_phoff := 64
  e_shoff := 1206272
  e_flags := 0
  e_ehsize := 64
  e_phentsize := 56
  e_phnum := 8
  e_shentsize := 64
  e_shnum := 29
  e_shstrndx := 28

theorem slice_eq : (elfBytes.slice 0 64).toList = (Shaped.elf64 expected).encode :=
  by decide +kernel

theorem header_prefix : (Shaped.elf64 expected).Prefix elfBlob := by
  apply Shaped.prefix_iff.mpr
  have bytes : elfBlob.out = Blob.bytes elfBytes := by simp [elfBlob, Blob.toBlob_eq_ofBytes]
  rw [bytes]
  exact (elfBytes.toList_slice 0 64 elfBytes.wf_true (by rw [elfBytes.len_eq]; decide)).symm.trans slice_eq

abbrev MainHeader := FileHeader elfBlob

def mainHeader : MainHeader := ⟨.elf64 expected, by decide +kernel, header_prefix⟩

/-- Kernel reduction uses only the six-byte window in the first packed leaf. -/
theorem probe_six : probe? (elfBytes.slice 0 6).toByteArray = some ⟨.elf64, .little⟩ :=
  by decide +kernel

/-- Transfer the identification to the whole blob without reducing its byte array. -/
theorem probe_blob : probe? elfBlob.out = some ⟨.elf64, .little⟩ := by
  obtain ⟨⟨w, ord⟩, e, hw, ho, _⟩ := probe?_of_valid_prefix header_prefix mainHeader.property.1
  change w = .elf64 at hw
  subst w
  cases ord
  · exact e
  · exact False.elim ((by decide : ELFDATA2MSB ≠ ELFDATA2LSB) ho)

instance mainHeaderProfile : SpecificSysV MainHeader where
  satisfies h := by
    rw [Subsingleton.elim h mainHeader]
    exact (by decide +kernel : (Shaped.elf64 expected).LinuxX86_64SysV)

instance mainHeaderSize : Blob.Sized MainHeader := View.sized .elf64

theorem header_length (h : MainHeader) : Blob.HasLen h 64 := Blob.hasLen_width h

def headerObject : Specific.ValidSysV := Specific.ofValidSysV MainHeader

theorem fields_eq (h : MainHeader) : project64 h = expected := by
  rw [Subsingleton.elim h mainHeader]
  rfl

theorem projected_bytes (h : MainHeader) :
    Blob.bytes (project64 h) = (elfBytes.slice 0 64).toByteArray := by
  rw [fields_eq]
  exact congrArg Blob.buffer slice_eq.symm

theorem header_image (h : MainHeader) :
    Blob.CanonImage h (Blob.toBlob (elfBytes.slice 0 64)) := by
  change Blob.CanonImage h (Blob.ofBytes (elfBytes.slice 0 64).toByteArray)
  rw [Subsingleton.elim h mainHeader, ← projected_bytes mainHeader]
  exact Blob.Bytes.spec mainHeader

/-- The entire file has a unique valid main-header prefix, even across layouts. -/
theorem file_prefix : Blob.UniquePrefix ValidHeader file 64 := by
  apply Blob.ValidPrefix.unique
  apply validPrefix_iff.mpr
  rw [show Blob.toBlob file = elfBlob from soleImage.only (Canon.image file).mem]
  exact ⟨_, mainHeader.property.1, rfl, header_prefix⟩

theorem parseLE_agrees (h : MainHeader) :
    parseLE (elfBytes.slice 0 64).toByteArray = some (project64 h) := by
  rw [fields_eq]
  decide +kernel

/-- Check the existing ordinary-numbering and table-span predicates on the fields,
using the certified whole-file length. No table entry is read. -/
theorem sliceReader_agrees (h : MainHeader) :
    Formats.ELF.HeaderSlice.decode elfBytes.readLE (Blob.length elfBlob) = some (numeric h) := by
  rw [elfBlob_length, Subsingleton.elim h mainHeader]
  decide +kernel

theorem file_not_header (h : MainHeader) : ¬Blob.IsImage file (Blob.toBlob h) := by
  intro e
  have len := congrArg Blob.length (soleImage.only e)
  rw [elfBlob_length, Subsingleton.elim h mainHeader] at len
  change Blob.length (Blob.toBlob expected) = 1208128 at len
  rw [Blob.Sized.size_eq (Canon.image expected).mem] at len
  exact (by decide : 64 ≠ 1208128) len

#print axioms probe_six
#print axioms probe_blob
#print axioms mainHeaderProfile
#print axioms header_length
#print axioms headerObject
#print axioms sliceReader_agrees
#print axioms file_not_header
#print axioms fields_eq
#print axioms projected_bytes
#print axioms header_image
#print axioms file_prefix
#print axioms parseLE_agrees

end Generated.LeanHdd.SqliteS4096
