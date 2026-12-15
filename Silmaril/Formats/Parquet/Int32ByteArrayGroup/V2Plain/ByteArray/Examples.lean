module

public import Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain.ByteArray.Thms
public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Optional.Chunk.Bytes.Examples
import all Silmaril.Formats.Parquet.FlatColumn.Defs
import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Thms

public section

namespace Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain.ByteArray.Examples

open FlatColumn.Expanded.OptionalChunkBytesExamples (header headerBytes header_wire)
open Page.HeaderWire

/-- Reuse the serialized Compact header with two slots and one null.
The two level bytes mark the second slot present. Its length is zero. -/
def source : Bytes := .ofList (headerBytes ++ [3, 2, 0, 0, 0, 0])

def frame : Page.Frame := ⟨header, ⟨0, 21⟩, ⟨21, 27⟩⟩

def slots : List (Option Bytes) := [none, some Bytes.empty]

def limits : Limits := { column := { maxPageBytes := 6, maxRows := 2 }, maxValueBytes := 0 }

theorem framed : ChunkFrames limits.column.framing source ⟨0, 27⟩ [frame] := by
  have hdr : sourceSlice source 0 21 = headerBytes := by decide +kernel
  refine ⟨by decide, by decide +kernel, by decide, ?_⟩
  exact .cons ⟨⟨by decide, rfl, by decide, rfl, rfl, by decide⟩, hdr ▸ header_wire, by decide⟩ (.nil 27)

private theorem levels : Hybrid.Wire 1 2 [3, 2] [0, 1] := by
  let run := Hybrid.Run.packed 1 [2]
  have wire := Hybrid.Wire.next (width := 1) (remaining := 2) (run := run)
    (by decide) (by unfold Hybrid.Run.Valid; decide) (by decide) .empty
  rw [show run.wire 1 ++ [] = [3, 2] by decide +kernel,
    show (run.values 1).take 2 ++ [] = [0, 1] by decide +kernel] at wire
  exact wire

theorem witnessed : FrameSlots .optional source frame slots := by
  refine ⟨⟨⟨2, 1, 2, 0, 2, 0, true⟩, .optional, .ofList [3, 2],
    rfl, rfl, rfl, by decide +kernel, rfl, rfl, rfl, rfl, rfl, by decide +kernel, rfl, [0, 1], levels, rfl⟩, ?_⟩
  simp [slots, Plain.ByteArray.lengthLimit]

/-- Under the tight byte, slot and value caps the actual chunk reader
and mixed-table callback return the witnessed frame and slots. -/
theorem null_then_empty (leaf : Footer.SchemaElement) (c : Footer.ColumnMetadata) (codec : c.codec = 0) :
    Page.readChunk limits.column.framing source ⟨0, 27⟩ = .ok [frame] ∧
      decodeByteArray limits .optional leaf c frame.value (FlatColumn.frameBody source frame) =
        .ok [none, some Bytes.empty] := by
  have fits : PageFits limits.column frame.value := by unfold PageFits; decide
  exact ⟨readChunk_wire framed, (callbackWire codec witnessed fits (by simp [slots, limits])).1⟩

/-- Even the null slot counts against the page row cap. -/
theorem one_slot_limit (leaf : Footer.SchemaElement) (c : Footer.ColumnMetadata) (codec : c.codec = 0)
    (xs : List (Option Bytes)) :
    decodeByteArray { limits with column.maxRows := 1 } .optional leaf c frame.value
      (FlatColumn.frameBody source frame) ≠ .ok xs := by
  intro read
  have cap := ((decodeByteArray_iff codec witnessed.1).mp read).1.2.2.2.2.2
  exact (by decide : ¬ 2 ≤ 1) cap

/-- With these same levels, a second empty length word inside a larger
declared body is trailing data. A null has no placeholder word. -/
theorem second_prefix {source : Bytes} {frame : Page.Frame} {l : Limits}
    (leaf : Footer.SchemaElement) (c : Footer.ColumnMetadata) (codec : c.codec = 0)
    (sections : Sections .optional source frame [false, true] [0, 0, 0, 0, 0, 0, 0, 0])
    (fits : PageFits l.column frame.value) :
    decodeByteArray l .optional leaf c frame.value (FlatColumn.frameBody source frame) =
      .error (.scalar (.plain .trailingBytes)) :=
  decodeByteArray_trailing (slots := slots) (extra := [0, 0, 0, 0]) codec sections fits
    (by decide) (by simp [slots, Plain.ByteArray.lengthLimit])

end Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain.ByteArray.Examples
