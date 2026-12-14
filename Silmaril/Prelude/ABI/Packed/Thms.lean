module

public import Silmaril.Prelude.ABI.Packed.Defs
public import Silmaril.Prelude.ABI.Named.Thms

/-! # Packing a filled layout preserves offsets and tags -/

public section

namespace Silmaril.ABI

open OffsetSet

variable {A τ : Type*} (a : A) [HasSize a τ] (xs : List τ)

@[simp] theorem dense_padding (tailPad : Bool) : (dense a xs).padding tailPad = [] := by
  rw [Plan.padding, dense_fields, Placement.padding_packed]

theorem dense_partition : Partition (dense a xs).fieldSet 0 (xs.map (size a)).sum := by
  apply (Placement.dense_partition _).congr
  rw [Plan.offsets_fieldSet, Plan.spans, dense_fields]
  rfl

namespace Plan

variable {α δ : Type*} (p : Plan α) (tailPad : Bool) (pad : Span → δ)

theorem fieldRows_tags : p.fieldRows.map (Named.rowMap Prod.snd) = p.tags.zip p.spans := by
  rw [fieldRows, List.map_map, spans, Placement.spans, List.zip_map_right]
  rfl

@[simp] theorem packed_tags :
    (p.packed tailPad pad).tags = (p.filledRows tailPad pad).map Prod.fst := by
  simp [packed, tags, Function.comp_def]

theorem packed_fields : (p.packed tailPad pad).fields =
    ((p.filled tailPad).map Span.length).map Placement.Field.packed := by
  rw [← filledRows_spans p tailPad pad]
  simp only [packed, fields, List.map_map, Function.comp_def]

@[simp] theorem packed_alignment : (p.packed tailPad pad).alignment = 1 := by
  rw [alignment, packed_fields, Placement.alignment_packed]

@[simp] theorem packed_padding (tail : Bool) :
    (p.packed tailPad pad).padding tail = [] := by
  rw [padding, packed_fields, Placement.padding_packed]

end Plan
end Silmaril.ABI
