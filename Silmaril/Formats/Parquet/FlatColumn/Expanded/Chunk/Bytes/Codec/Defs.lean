module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Defs

@[expose] public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded

/-- Common footer declarations for a flat PLAIN INT32 chunk. The schema
binding and the byte relation separately enforce the leaf's repetition. -/
def PlainInt32Metadata (codecId : Int) (name : String)
    (group : Footer.RowGroup) (column : Footer.ColumnChunk) : Prop :=
  column.metadata.pathInSchema = [name] ∧ column.metadata.physicalType = .int32 ∧
  0 ∈ column.metadata.encodings ∧ column.metadata.codec = codecId ∧
  column.metadata.dictionaryPageOffset = none ∧ column.metadata.indexPageOffset = none ∧
  column.metadata.numValues = group.numRows

namespace RequiredChunk

/-- Footer codecs with default-table uniqueness for both V2 compression flags.
Legacy LZ4 uses Hadoop framing. LZ4_RAW is a different codec. -/
inductive ChunkCodec where
  | uncompressed | gzip | lz4Hadoop
  deriving DecidableEq, Repr

def ChunkCodec.id : ChunkCodec → Int
  | .uncompressed => Payload.Codec.uncompressed.id
  | .gzip => Payload.Codec.gzip.id
  | .lz4Hadoop => Payload.Codec.lz4.id

/-- The footer pins the declared codec even on pages whose values are raw.
The caller associates this column with its position in the group. -/
def CodecChunk {snapshot : Snapshot.Checked} {name : String} (codec : ChunkCodec) (framing : Page.Limits)
    (binding : Binding snapshot ⟨name, .int32, .required⟩) (group : Footer.RowGroup)
    (column : Footer.ColumnChunk) (chunk : Footer.Span) (slots : List (Option Int32)) : Prop :=
  Page.columnSpan snapshot.footer.start column.metadata = some chunk ∧
  ChunkBytes PageBody.table codec.id framing snapshot.bytes chunk group.numRows.toNat slots ∧
  PlainInt32Metadata codec.id binding.leaf.name group column

end RequiredChunk

end Silmaril.Formats.Parquet.FlatColumn.Expanded
