module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Selected.Defs
public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Codec.Defs
public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Optional.Chunk.Bytes.Defs

public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.OptionalChunk

/-- One optional leaf in one checked footer group. The footer pins a lawful
codec and the exact span of the independent V2 PLAIN nullable slots. -/
structure SelectedChunk (codec : RequiredChunk.ChunkCodec) (framing : Page.Limits)
    {snapshot : Snapshot.Checked} {name : String}
    (binding : Binding snapshot ⟨name, .int32, .optional⟩)
    (group : Footer.RowGroup) (column : Footer.ColumnChunk) (chunk : Footer.Span)
    (slots : List (Option Int32)) : Prop extends SingleInt32Column binding group column chunk where
  pinned : column.metadata.codec = codec.id
  bytes : ChunkBytes PageBody.table codec.id framing snapshot.bytes chunk group.numRows.toNat slots

end Silmaril.Formats.Parquet.FlatColumn.Expanded.OptionalChunk
