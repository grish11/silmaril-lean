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

@[simp] theorem packed_spans :
    (p.packed tailPad pad).spans = p.filled tailPad := by
  rw [spans, packed_fields]
  exact Placement.dense_filled _ _

/-- Discard the new dense index and alignment. The original tagged rows, including
the original alignment metadata, reappear at their original offsets. -/
theorem packed_rows :
    (p.packed tailPad pad).fieldRows.map (Named.rowMap Prod.snd) = p.filledRows tailPad pad := by
  rw [fieldRows_tags, packed_tags, packed_spans, ← filledRows_spans p tailPad pad]
  exact (List.zip_of_prod rfl rfl).symm

theorem packed_relabel :
    (p.packed tailPad pad).fieldSet.relabel Prod.snd = p.filledSet tailPad pad :=
  Named.Disjoint.ext (congrArg Named.Finite.ofList (p.packed_rows tailPad pad))

theorem packed_partition : Partition (p.packed tailPad pad) 0 (p.endOffset tailPad) :=
  (p.filledSet_partition tailPad pad).congr (by rw [offsets_plan, packed_spans, offsets_filledSet])

/-- Bound the positions of empty fields as well as the occupied bytes. -/
theorem packed_fits : Fits (p.packed tailPad pad) 0 (p.endOffset tailPad) :=
  (p.filledSet_fits tailPad pad).congr (by rw [offsets_plan, packed_spans, offsets_filledSet])

theorem packed_injective : Function.Injective (fun p : Plan α => p.packed tailPad pad) := by
  intro p q h
  apply filledSet_injective tailPad pad
  simpa only [packed_relabel] using congrArg (fun x => x.fieldSet.relabel Prod.snd) h

end Plan
end Silmaril.ABI
