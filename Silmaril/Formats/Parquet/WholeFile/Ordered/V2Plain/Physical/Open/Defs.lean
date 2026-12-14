module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Batch.Defs

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Open

open ThriftCompact

/-- The typed footer omits converted_type (6) and logicalType (10).
Index the same schema list in the original Compact bytes to exclude
both annotations on the root and on every physical leaf. -/
def UnannotatedSchema {limits : Int32ByteArrayGroup.Limits} (file : File limits) : Prop :=
  let r : Traversal.Reader := ⟨Footer.fileBytes file.bytes file.footer.start file.footer.stop,
    limits.snapshot.footer.compact, limits.snapshot.footer.varintMode⟩
  ∃ depth spans start stop,
    r.limits.maxDepth = depth + 1 ∧
    Wire.IndexedFieldsWire r.mode r.limits depth 0 0 r.source.toList spans ∧
    spans.length ≤ r.limits.maxStructFields ∧
    spans.filter (·.id == 2) = [⟨2, .payload .list, start, stop⟩] ∧
    Footer.Wire.StructListWire r (fun fs _ => fs.all (fun f => f.id != 6 && f.id != 10) = true)
      start stop file.metadata.schema

/-- Policy for both physical binders. The independent group already
supplies codec 0, the data span and one slot per row. -/
structure PlainChunk (chunk : Footer.ColumnChunk) : Prop where
  encodings : RecursiveSchema.SupportedEncodings chunk.metadata
  dictionary : chunk.metadata.dictionaryPageOffset = none
  index : chunk.metadata.indexPageOffset = none
  unindexed : RecursiveSchema.Repeated.Chunk.Unindexed chunk

/-- Sufficient conditions for reading all physical leaves before
projection. These refer only to the independent file and reader limits. -/
structure Eligible {limits : Int32ByteArrayGroup.Limits} (file : File limits)
    (caps : RecursiveSchema.Tree.Physical.Limits) : Prop where
  schema : UnannotatedSchema file
  framing : limits.column.framing = caps.rows.chunk.framing
  values : limits.maxValueBytes ≤ caps.values.valueBytes
  suffix : limits.column.maxPageBytes ≤ caps.values.totalBytes
  width : file.schema.width ≤ caps.rows.maxColumns
  slots : ∀ g ∈ file.metadata.rowGroups, RecursiveSchema.Tree.Rows.declaredSlots g ≤ caps.rows.maxSlots
  chunks : ∀ g ∈ file.metadata.rowGroups, ∀ c ∈ g.columns, PlainChunk c ∧
    ∀ span frames, Page.columnSpan file.footer.start c.metadata = some span →
      Page.HeaderWire.ChunkFrames limits.column.framing file.bytes span frames → ChunkBounds caps c span frames

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Open
