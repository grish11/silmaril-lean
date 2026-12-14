module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Codec.Defs

@[expose] public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk

/-- A chunk of a flat required INT32 leaf declaring PLAIN and GZIP. The
caller associates the column with its position in the footer group. -/
def GzipChunk {snapshot : Snapshot.Checked} {name : String} (framing : Page.Limits)
    (binding : Binding snapshot ⟨name, .int32, .required⟩) (group : Footer.RowGroup)
    (column : Footer.ColumnChunk) (chunk : Footer.Span) (slots : List (Option Int32)) : Prop :=
  CodecChunk .gzip framing binding group column chunk slots

end Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk
