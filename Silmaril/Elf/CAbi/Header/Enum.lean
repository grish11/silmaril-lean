module

public import Silmaril.Elf.CAbi.Header.Defs
public import Silmaril.Prelude.CEnum.Thms
import Silmaril.Prelude.CEnum.Derive

/-! # ELF file types

An optional typed view of the raw ELF64 header. The five generic gABI codes
form a closed vocabulary. OS- and processor-specific codes remain intact.
-/

@[expose] public section
namespace Silmaril.Elf.CAbi.Header

@[c_enum UInt16 (noType = 0, rel = 1, exec = 2, dyn = 3, core = 4)]
inductive FileType where
  | noType | rel | exec | dyn | core
  deriving DecidableEq, Repr

def Elf64_Ehdr.fileType (h : Elf64_Ehdr) : CEnum.Open FileType :=
  ⟨UInt16.ofBitVec h.e_type⟩

theorem Elf64_Ehdr.fileType_raw (h : Elf64_Ehdr) :
    (h.fileType.raw : UInt16).toBitVec = h.e_type := rfl

theorem FileType.codes :
    (FileType.noType : UInt16).toBitVec = ET_NONE ∧
    (FileType.rel : UInt16).toBitVec = ET_REL ∧
    (FileType.exec : UInt16).toBitVec = ET_EXEC ∧
    (FileType.dyn : UInt16).toBitVec = ET_DYN ∧
    (FileType.core : UInt16).toBitVec = ET_CORE :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem FileType.size : (CLayout.storage FileType).size = e_typeSize := rfl

theorem FileType.reserved (c : UInt16) (h : 4 < c.toNat) :
    (CEnum.Open.mk (T := FileType) c).known? = none := by
  rw [CEnum.Open.unknown_iff, CEnum.valid_iff]
  rintro ⟨t, rfl⟩
  cases t <;> contradiction

example : (CEnum.Open.mk (T := FileType) (UInt16.ofBitVec ET_LOOS)).known? = none := rfl
example : (CEnum.Open.mk (T := FileType) (UInt16.ofBitVec ET_HIPROC)).known? = none := rfl

end Silmaril.Elf.CAbi.Header
