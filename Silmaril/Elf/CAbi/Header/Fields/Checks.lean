module

import Silmaril.Elf.CAbi.Header.Fields.Named.Thms

namespace Silmaril.Elf.CAbi.Header

open OffsetSet

example : Field.rows32.map Span.toPair =
    [(0, 16), (16, 2), (18, 2), (20, 4), (24, 4), (28, 4), (32, 4), (36, 4),
     (40, 2), (42, 2), (44, 2), (46, 2), (48, 2), (50, 2)] := by decide +kernel

example : Field.rows64.map Span.toPair =
    [(0, 16), (16, 2), (18, 2), (20, 4), (24, 8), (32, 8), (40, 8), (48, 4),
     (52, 2), (54, 2), (56, 2), (58, 2), (60, 2), (62, 2)] := by decide +kernel

example : Partition (default : Elf32Layout) 0 52 := inferInstance
example : Fits (default : Elf32Layout) 0 52 := inferInstance
example (h : Elf64_Ehdr) : Partition h 0 64 := inferInstance
example (h : Elf64_Ehdr) : Fits h 0 64 := inferInstance

-- EI_PAD through EI_NIDENT belong to the single identification row.
example : (Span.mk EI_PAD (EI_NIDENT - EI_PAD)).Within Field.e_ident.span32 ∧
    (Span.mk EI_PAD (EI_NIDENT - EI_PAD)).Within Field.e_ident.span64 := by decide +kernel

example (h : Elf64_Ehdr) : Field.e_shstrndx.span64 ∈ fieldSetObject64.pairs h :=
  (fieldSetObject64_mem h _).2 ⟨.e_shstrndx, rfl⟩

example : FiniteObj.toSet.obj finiteFieldObject32 = fieldSetObject32 := rfl
example : FiniteObj.toSet.obj finiteFieldObject64 = fieldSetObject64 := rfl

-- Both named objects keep the original carrier and its plain offset instances.
example (h : namedFieldObject32.obj.carrier) :
    (Field.e_entry, Field.e_entry.span32) ∈ Named.rows h :=
  (mem_namedFieldLayout32 _ _).2 rfl

example (h : namedFieldObject64.obj.carrier) :
    toDisjoint h = fieldLayout64 ∧ Partition h 0 64 ∧ Fits h 0 64 :=
  ⟨rfl, inferInstance, inferInstance⟩

example (h : Elf64_Ehdr) :
    (Named.DisjointObj.normalize namedFieldObject64).hom.fn h = namedFieldLayout64 := rfl

end Silmaril.Elf.CAbi.Header
