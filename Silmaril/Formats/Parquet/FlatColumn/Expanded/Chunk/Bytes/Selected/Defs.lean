module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Defs

/-! Shared footer conditions for one flat INT32 leaf and one row group,
and the independent required V2 PLAIN witness for that selection. -/

public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded

/-- The sole column of a checked snapshot. The binding fixes its repetition
and there is no dictionary or index page before the data pages. -/
structure SingleInt32Column {snapshot : Snapshot.Checked} {name : String} {layout : Layout}
    (binding : Binding snapshot ⟨name, .int32, layout⟩)
    (group : Footer.RowGroup) (column : Footer.ColumnChunk) (chunk : Footer.Span) : Prop where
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

namespace RequiredChunk

open Silmaril.Formats.Compression

/-- The required leaf's own codec, span and group row count index its bytes. -/
structure SelectedChunk (t : Lossless.Table Lossless.Bytes Int) (framing : Page.Limits)
    {snapshot : Snapshot.Checked} {name : String}
    (binding : Binding snapshot ⟨name, .int32, .required⟩)
    (group : Footer.RowGroup) (column : Footer.ColumnChunk) (chunk : Footer.Span)
    (slots : List (Option Int32)) : Prop extends SingleInt32Column binding group column chunk where
  bytes : ChunkBytes t column.metadata.codec framing snapshot.bytes chunk group.numRows.toNat slots

end RequiredChunk

end Silmaril.Formats.Parquet.FlatColumn.Expanded
