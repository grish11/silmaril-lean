module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Codec.Defs
public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Optional.Chunk.Bytes.Defs

@[expose] public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.OptionalChunk

/-- A nullable chunk with a footer-pinned codec and span. Its position in
the group is supplied by the caller. -/
def CodecChunk {snapshot : Snapshot.Checked} {name : String}
    (codec : RequiredChunk.ChunkCodec) (framing : Page.Limits)
    (binding : Binding snapshot ⟨name, .int32, .optional⟩) (group : Footer.RowGroup)
    (column : Footer.ColumnChunk) (chunk : Footer.Span) (slots : List (Option Int32)) : Prop :=
  Page.columnSpan snapshot.footer.start column.metadata = some chunk ∧
  ChunkBytes PageBody.table codec.id framing snapshot.bytes chunk group.numRows.toNat slots ∧
  PlainInt32Metadata codec.id binding.leaf.name group column

end Silmaril.Formats.Parquet.FlatColumn.Expanded.OptionalChunk
