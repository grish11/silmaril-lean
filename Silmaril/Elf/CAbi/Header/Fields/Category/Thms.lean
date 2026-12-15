module

public import Silmaril.Elf.CAbi.Header.Fields.Thms
public import Silmaril.Prelude.OffsetSet.Category.Thms

/-! # ELF main header fields as offset-set objects -/

@[expose] public section
namespace Silmaril.Elf.CAbi.Header

open OffsetSet (DisjointObj FiniteObj SetObj)

abbrev fieldObject32 : DisjointObj := DisjointObj.of Elf32Layout
abbrev finiteFieldObject32 : FiniteObj := DisjointObj.toFinite.obj fieldObject32
abbrev fieldSetObject32 : SetObj := DisjointObj.toSet.obj fieldObject32

abbrev fieldObject64 : DisjointObj := DisjointObj.of Elf64_Ehdr
abbrev finiteFieldObject64 : FiniteObj := DisjointObj.toFinite.obj fieldObject64
abbrev fieldSetObject64 : SetObj := DisjointObj.toSet.obj fieldObject64

theorem fieldSetObject32_mem (h : Elf32Layout) (s : Span) :
    s ∈ fieldSetObject32.pairs h ↔ ∃ f : Field, f.span32 = s :=
  Field.mem_rows32 s

theorem fieldSetObject64_mem (h : Elf64_Ehdr) (s : Span) :
    s ∈ fieldSetObject64.pairs h ↔ ∃ f : Field, f.span64 = s :=
  Field.mem_rows64 s

theorem normalize_fields32 (h : Elf32Layout) :
    (DisjointObj.normalize fieldObject32).hom.fn h = fieldLayout32 := rfl

theorem normalize_fields64 (h : Elf64_Ehdr) :
    (DisjointObj.normalize fieldObject64).hom.fn h = fieldLayout64 := rfl

end Silmaril.Elf.CAbi.Header
