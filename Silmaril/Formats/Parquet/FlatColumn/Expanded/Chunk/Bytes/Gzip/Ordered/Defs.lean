module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Gzip.Defs
public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Defs

/-! Any positive number of distinct flat required V2 PLAIN INT32 GZIP columns. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk

variable {snapshot : Snapshot.Checked} {names : List String}

/-- Specialize every footer chunk to GZIP. -/
abbrev GzipChunks (framing : Page.Limits) (leaves : RequiredLeaves snapshot names) :=
  CodecChunks (fun _ _ => .gzip) framing leaves

abbrev GzipOrderedGroup (framing : Page.Limits) (leaves : RequiredLeaves snapshot names) :=
  CodecOrderedGroup (fun _ _ => .gzip) framing leaves

abbrev GzipOrdered (framing : Page.Limits) (leaves : RequiredLeaves snapshot names) :=
  CodecOrdered (fun _ _ => .gzip) framing leaves

end Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk
