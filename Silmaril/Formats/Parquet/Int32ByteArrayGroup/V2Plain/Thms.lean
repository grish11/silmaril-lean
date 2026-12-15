module

public import Silmaril.Formats.Parquet.Int32ByteArrayGroup.Defs
public import Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain.Defs
import Silmaril.Proofs.Formats.Parquet.Int32ByteArrayGroup.V2Plain

/-! Agreement of the Arrow INT32 page callback with independent V2 PLAIN
witnesses. The column codec is UNCOMPRESSED. Either V2 flag is allowed. -/

public section

namespace Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain

variable {limits : Limits} {layout : FlatColumn.Layout} {leaf : Footer.SchemaElement}
  {metadata : Footer.ColumnMetadata} {source : Bytes} {frame : Page.Frame}
  {observed expected : List (Option Int32)}

/-- For an independently witnessed page, the numeric caps characterize
success, and the only possible result is the exact ordered slot list. -/
theorem decodeInt32_iff (codec : metadata.codec = 0)
    (witness : FrameSlots layout metadata.codec source frame expected) :
    decodeInt32 limits layout leaf metadata frame.value (FlatColumn.frameBody source frame) = .ok observed ↔
      PageFits limits.column frame.value ∧ observed = expected :=
  Proofs.Formats.Parquet.Int32ByteArrayGroup.V2Plain.decodeInt32_iff codec witness

/-- The independent page semantics and bounds suffice for the actual callback. -/
theorem decodeInt32_complete (codec : metadata.codec = 0)
    (witness : FrameSlots layout metadata.codec source frame expected) (fits : PageFits limits.column frame.value) :
    decodeInt32 limits layout leaf metadata frame.value (FlatColumn.frameBody source frame) = .ok expected :=
  (decodeInt32_iff codec witness).mpr ⟨fits, rfl⟩

/-- Both lists reconstruct from the same mask and values, including every
optional null position. Required witnesses have only present slots. -/
theorem decodeInt32_eq (codec : metadata.codec = 0)
    (witness : FrameSlots layout metadata.codec source frame expected)
    (read : decodeInt32 limits layout leaf metadata frame.value (FlatColumn.frameBody source frame) = .ok observed) :
    observed = expected :=
  ((decodeInt32_iff codec witness).mp read).2

/-- Successful decoding preserves the exact validity mask and signed PLAIN
values in wire order. The caller supplies the same layout as the witness. -/
theorem decodeInt32_projections (codec : metadata.codec = 0)
    (witness : FrameSlots layout metadata.codec source frame expected)
    (read : decodeInt32 limits layout leaf metadata frame.value (FlatColumn.frameBody source frame) = .ok observed) :
    observed.map Option.isSome = expected.map Option.isSome ∧ observed.filterMap id = expected.filterMap id :=
  (decodeInt32_eq codec witness read) ▸ ⟨rfl, rfl⟩

end Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain
