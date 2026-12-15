module

public import Silmaril.Prelude.Span.Defs
public import Silmaril.Elf.CAbi.Header.Defs

/-! # Fields of the ELF main file header

The [gABI header](https://gabi.xinuos.com/elf/02-eheader.html) has the same
field order in both classes. Only the address and file offsets change
[width](https://gabi.xinuos.com/elf/01-intro.html#data-representation).
Byte order does not affect the layout.
-/

@[expose] public section
namespace Silmaril.Elf.CAbi.Header

/-- A single point for the ELF32 schema, independent of any decoded record. -/
structure Elf32Layout where

/-- Top-level fields. The identification array includes its padding. -/
inductive Field where
  | e_ident | e_type | e_machine | e_version | e_entry | e_phoff | e_shoff | e_flags
  | e_ehsize | e_phentsize | e_phnum | e_shentsize | e_shnum | e_shstrndx
  deriving DecidableEq, Repr

namespace Field

def all : List Field :=
  [.e_ident, .e_type, .e_machine, .e_version, .e_entry, .e_phoff, .e_shoff, .e_flags,
   .e_ehsize, .e_phentsize, .e_phnum, .e_shentsize, .e_shnum, .e_shstrndx]

/-- The existing C ABI offset and size for each member of `Elf64_Ehdr`. -/
def span64 : Field → Span
  | .e_ident => ⟨e_identOffset, e_identSize⟩
  | .e_type => ⟨e_typeOffset, e_typeSize⟩
  | .e_machine => ⟨e_machineOffset, e_machineSize⟩
  | .e_version => ⟨e_versionOffset, e_versionSize⟩
  | .e_entry => ⟨e_entryOffset, e_entrySize⟩
  | .e_phoff => ⟨e_phoffOffset, e_phoffSize⟩
  | .e_shoff => ⟨e_shoffOffset, e_shoffSize⟩
  | .e_flags => ⟨e_flagsOffset, e_flagsSize⟩
  | .e_ehsize => ⟨e_ehsizeOffset, e_ehsizeSize⟩
  | .e_phentsize => ⟨e_phentsizeOffset, e_phentsizeSize⟩
  | .e_phnum => ⟨e_phnumOffset, e_phnumSize⟩
  | .e_shentsize => ⟨e_shentsizeOffset, e_shentsizeSize⟩
  | .e_shnum => ⟨e_shnumOffset, e_shnumSize⟩
  | .e_shstrndx => ⟨e_shstrndxOffset, e_shstrndxSize⟩

/-- `Elf32_Addr` and `Elf32_Off` occupy four bytes. All other widths are unchanged. -/
def width32 : Field → Nat
  | .e_entry | .e_phoff | .e_shoff => 4
  | f => f.span64.length

/-- Derive each offset by adding the widths of the preceding members. -/
def span32 (f : Field) : Span :=
  ⟨((all.takeWhile (· != f)).map width32).sum, f.width32⟩

def rows32 : List Span := all.map span32
def rows64 : List Span := all.map span64

/-- The main field containing each observation of the ELF64 slice reader. -/
def ofSlice : Formats.ELF.HeaderSlice.Field → Field
  | .magic | .elfClass | .dataEncoding | .identVersion | .osABI | .abiVersion => .e_ident
  | .fileType => .e_type
  | .machine => .e_machine
  | .version => .e_version
  | .entry => .e_entry
  | .programOffset => .e_phoff
  | .sectionOffset => .e_shoff
  | .flags => .e_flags
  | .headerSize => .e_ehsize
  | .programEntrySize => .e_phentsize
  | .programCount => .e_phnum
  | .sectionEntrySize => .e_shentsize
  | .sectionCount => .e_shnum
  | .sectionNameIndex => .e_shstrndx

end Field
end Silmaril.Elf.CAbi.Header
