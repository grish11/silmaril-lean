module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Defs

/-! A single flat REQUIRED INT32 leaf and a single row group. The binding
identifies the leaf in the typed footer. The column's own codec, span and
group row count index the independent V2 PLAIN chunk witness. -/

public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk

open Silmaril.Formats.Compression

/-- The sole column of a checked snapshot, including the bytes of its pages.
In this profile the data page offset is the start of the chunk. -/
structure SelectedChunk (t : Lossless.Table Lossless.Bytes Int) (framing : Page.Limits)
    {snapshot : Snapshot.Checked} {name : String}
    (binding : Binding snapshot ⟨name, .int32, .required⟩)
    (group : Footer.RowGroup) (column : Footer.ColumnChunk) (chunk : Footer.Span)
    (slots : List (Option Int32)) : Prop where
  schema : ∃ root, snapshot.metadata.schema = [root, binding.leaf] ∧ root.numChildren = some 1
  groups : snapshot.metadata.rowGroups = [group]
  groupAt : snapshot.groupAt 0 = some group
  columns : group.columns = [column]
  path : column.metadata.pathInSchema = [binding.leaf.name]
  physical : column.metadata.physicalType = .int32
  plain : 0 ∈ column.metadata.encodings
  dictionary : column.metadata.dictionaryPageOffset = none
  indexPage : column.metadata.indexPageOffset = none
  span : Page.columnSpan snapshot.footer.start column.metadata = some chunk
  nonnegative : 0 ≤ group.numRows
  fileRows : snapshot.metadata.numRows = group.numRows
  values : column.metadata.numValues = group.numRows
  bytes : ChunkBytes t column.metadata.codec framing snapshot.bytes chunk group.numRows.toNat slots

end Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk
