module

import Silmaril.Formats.Sqlite.File.Header.Fields.Named.Thms

namespace Silmaril.Formats.Sqlite.File.Header.Raw

open OffsetSet

-- The published database header table, in byte order.
example : Field.rows.map Span.toPair =
    [(0, 16), (16, 2), (18, 1), (19, 1), (20, 1), (21, 1), (22, 1), (23, 1),
     (24, 4), (28, 4), (32, 4), (36, 4), (40, 4), (44, 4), (48, 4), (52, 4),
     (56, 4), (60, 4), (64, 4), (68, 4), (72, 20), (92, 4), (96, 4)] := by decide +kernel

example (h : Raw) : Partition h 0 100 := inferInstance
example (h : Raw) : Fits h 0 100 := inferInstance
example (h : Validated) : Partition h 0 100 := inferInstance
example (h : Validated) : Fits h 0 100 := inferInstance

-- The reserved-byte count belongs to the header. The per-page reserve does not.
example : Field.reserved.span = ⟨20, 1⟩ ∧ Field.expansion.span = ⟨72, 20⟩ := ⟨rfl, rfl⟩

example (h : Raw) : Field.expansion.span ∈ fieldSetObject.pairs h :=
  (fieldSetObject_mem h _).2 ⟨.expansion, rfl⟩

example : FiniteObj.toSet.obj finiteFieldObject = fieldSetObject := rfl

example (h : Validated) : (DisjointObj.toSet.map Validated.forgetValidation).hom.fn h = h.raw := rfl

-- Validation does not change the named rows or the existing sorted projection.
example (h : Validated.namedFieldObject.obj.carrier) :
    Named.rows h = Named.rows h.raw ∧ toDisjoint h = fieldLayout := ⟨rfl, rfl⟩

example (h : namedFieldObject.obj.carrier) :
    (Field.expansion, Field.expansion.span) ∈ Named.rows h :=
  (mem_namedFieldLayout _ _).2 rfl

example (h : Raw) (i : Nat) (hi : i < 100) :
    ∃! p : Named.Row Field, p ∈ Named.rows h ∧ i ∈ OffsetSet.bytes p.2 :=
  Named.owner h ((fieldPartition h).covers ⟨Nat.zero_le i, hi⟩)

end Silmaril.Formats.Sqlite.File.Header.Raw
