module

public import Silmaril.Elf.CAbi.Header.Fields.Category.Thms
public import Silmaril.Prelude.OffsetSet.Named.Category.Thms

/-! # Named fields of the ELF main headers

Each row pairs an existing wire field with its span. The carrier instances
reuse the plain offset interpretation, including its sorted representation.
-/

@[expose] public section
namespace Silmaril.Elf.CAbi.Header

open OffsetSet

def Field.namedRows32 : List (Named.Row Field) := Field.all.map fun f => (f, f.span32)

def namedFieldLayout32 : Named.Disjoint Field :=
  Named.Disjoint.ofCheck Field.namedRows32 (by decide +kernel)

@[simp] theorem mem_namedFieldLayout32 (f : Field) (s : Span) :
    (f, s) ∈ Named.rows namedFieldLayout32 ↔ f.span32 = s := by
  simp [namedFieldLayout32, Named.listRows, Field.namedRows32]

theorem erase_namedFieldLayout32 :
    Named.erase namedFieldLayout32.val.members = offsets fieldLayout32 :=
  Named.erase_listRows Field.namedRows32

@[simp] theorem offsets_namedFieldLayout32 : offsets namedFieldLayout32 = offsets fieldLayout32 :=
  (Named.erase_rows namedFieldLayout32).symm.trans erase_namedFieldLayout32

@[simp] theorem toDisjoint_namedFieldLayout32 : toDisjoint namedFieldLayout32 = fieldLayout32 :=
  SortedDisjoint.ext ((offsets_toDisjoint _).trans offsets_namedFieldLayout32)

instance : Partition namedFieldLayout32 0 52 :=
  Field.partition32.congr offsets_namedFieldLayout32.symm

instance : Fits namedFieldLayout32 0 52 :=
  Field.rows32_fit.congr offsets_namedFieldLayout32.symm

instance : Named.HasDisjointRows Field Elf32Layout :=
  Named.HasDisjointRows.withOffsets (fun _ => namedFieldLayout32) fun _ => erase_namedFieldLayout32

@[simp] theorem toNamedDisjoint_fields32 (h : Elf32Layout) :
    Named.toNamedDisjoint h = namedFieldLayout32 := rfl

abbrev namedFieldObject32 : Named.DisjointObj Field := Named.DisjointObj.of Elf32Layout

@[simp] theorem forgetLabels_namedFieldObject32 :
    Named.DisjointObj.forgetLabels.obj namedFieldObject32 = fieldObject32 :=
  Named.DisjointObj.forgetLabels_of Elf32Layout

def Field.namedRows64 : List (Named.Row Field) := Field.all.map fun f => (f, f.span64)

def namedFieldLayout64 : Named.Disjoint Field :=
  Named.Disjoint.ofCheck Field.namedRows64 (by decide +kernel)

@[simp] theorem mem_namedFieldLayout64 (f : Field) (s : Span) :
    (f, s) ∈ Named.rows namedFieldLayout64 ↔ f.span64 = s := by
  simp [namedFieldLayout64, Named.listRows, Field.namedRows64]

theorem erase_namedFieldLayout64 :
    Named.erase namedFieldLayout64.val.members = offsets fieldLayout64 :=
  Named.erase_listRows Field.namedRows64

@[simp] theorem offsets_namedFieldLayout64 : offsets namedFieldLayout64 = offsets fieldLayout64 :=
  (Named.erase_rows namedFieldLayout64).symm.trans erase_namedFieldLayout64

@[simp] theorem toDisjoint_namedFieldLayout64 : toDisjoint namedFieldLayout64 = fieldLayout64 :=
  SortedDisjoint.ext ((offsets_toDisjoint _).trans offsets_namedFieldLayout64)

instance : Partition namedFieldLayout64 0 64 :=
  Field.partition64.congr offsets_namedFieldLayout64.symm

instance : Fits namedFieldLayout64 0 64 :=
  Field.rows64_fit.congr offsets_namedFieldLayout64.symm

instance : Named.HasDisjointRows Field Elf64_Ehdr :=
  Named.HasDisjointRows.withOffsets (fun _ => namedFieldLayout64) fun _ => erase_namedFieldLayout64

@[simp] theorem toNamedDisjoint_fields64 (h : Elf64_Ehdr) :
    Named.toNamedDisjoint h = namedFieldLayout64 := rfl

abbrev namedFieldObject64 : Named.DisjointObj Field := Named.DisjointObj.of Elf64_Ehdr

@[simp] theorem forgetLabels_namedFieldObject64 :
    Named.DisjointObj.forgetLabels.obj namedFieldObject64 = fieldObject64 :=
  Named.DisjointObj.forgetLabels_of Elf64_Ehdr

end Silmaril.Elf.CAbi.Header
