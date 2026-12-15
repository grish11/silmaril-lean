module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Defs
public import Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain.Column.Defs

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain

/-- Additional limits and policy of the complete ordered reader. The file
already witnesses the footer, every frame, and the page and value caps. -/
structure File.ReaderFits {limits : Int32ByteArrayGroup.Limits} (file : File limits) : Prop where
  bytes : file.bytes.length ≤ limits.maxFileBytes
  chunks : ∀ g ∈ file.metadata.rowGroups, ∀ c ∈ g.columns,
    Int32ByteArrayGroup.V2Plain.ChunkFits limits.column g c ∧
    ∀ frames, Page.HeaderWire.ChunkFrames limits.column.framing file.bytes
      (Int32ByteArrayGroup.V2Plain.dataSpan c.metadata) frames → ∀ f ∈ frames, f.value.crc = none

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain
