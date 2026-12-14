module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Defs

@[expose] public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk

/-- A chunk of a flat required INT32 leaf declaring PLAIN and GZIP. The
caller associates the column with its position in the footer group. -/
def GzipChunk {snapshot : Snapshot.Checked} {name : String} (framing : Page.Limits)
    (binding : Binding snapshot ⟨name, .int32, .required⟩) (group : Footer.RowGroup)
    (column : Footer.ColumnChunk) (chunk : Footer.Span) (slots : List (Option Int32)) : Prop :=
  Page.columnSpan snapshot.footer.start column.metadata = some chunk ∧
  ChunkBytes PageBody.table 2 framing snapshot.bytes chunk group.numRows.toNat slots ∧
  column.metadata.pathInSchema = [binding.leaf.name] ∧ column.metadata.physicalType = .int32 ∧
  0 ∈ column.metadata.encodings ∧ column.metadata.codec = 2 ∧
  column.metadata.dictionaryPageOffset = none ∧ column.metadata.indexPageOffset = none ∧
  column.metadata.numValues = group.numRows

end Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk
