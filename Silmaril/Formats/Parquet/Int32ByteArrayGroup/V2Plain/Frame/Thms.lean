module

public import Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain.Frame.Defs
public import Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain.Thms
import Silmaril.Proofs.Formats.Parquet.Int32ByteArrayGroup.V2Plain.Frame

public section

namespace Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain

variable {layout : FlatColumn.Layout} {source : Bytes} {frame : Page.Frame} {slots : List (Option Int32)}

/-- The codec-0 witness fixes both page sizes, the V2 counts and required presence. -/
theorem FrameSlots.facts (witness : FrameSlots layout 0 source frame slots) :
    ∃ info, FrameFacts layout frame.value slots info :=
  Proofs.Formats.Parquet.Int32ByteArrayGroup.V2Plain.Frame.facts witness

/-- Null slots contribute to the column reader's declared count. -/
theorem FrameSlots.length (witness : FrameSlots layout 0 source frame slots) :
    slots.length = FlatColumn.pageSlots frame.value := by
  obtain ⟨_, h⟩ := witness.facts
  simpa only [FlatColumn.pageSlots, h.kind] using h.length

/-- For a witnessed page within bounds, the codec-0 PLAIN policy admits
the header exactly when the CRC is absent. -/
theorem admitPage_iff_no_crc {limits : FlatColumn.Limits} {ε : Type}
    (witness : FrameSlots layout 0 source frame slots)
    (fits : PageFits limits frame.value) :
    FlatColumn.admitPage (ε := ε) .uncompressed limits Plain.ByteArray.File.policy layout frame.value = .ok () ↔
      frame.value.crc = none :=
  Proofs.Formats.Parquet.Int32ByteArrayGroup.V2Plain.Frame.admitPage_iff_no_crc witness fits

/-- The checked callback returns all witnessed slots. For codec 0 the
CRC restriction belongs to the separate header admission step. -/
theorem runPage_ok {limits : Limits} {leaf : Footer.SchemaElement} {metadata : Footer.ColumnMetadata}
    (codec : metadata.codec = 0) (witness : FrameSlots layout metadata.codec source frame slots)
    (fits : PageFits limits.column frame.value) (rep : leaf.repetition = some layout.repetition) :
    FlatColumn.runPage .uncompressed limits.column (decodeInt32 limits layout) leaf metadata source frame =
      .ok slots :=
  Proofs.Formats.Parquet.Int32ByteArrayGroup.V2Plain.Frame.runPage_ok codec witness fits rep

end Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain
