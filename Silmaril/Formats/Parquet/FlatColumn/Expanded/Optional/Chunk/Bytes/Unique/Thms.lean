module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Optional.Chunk.Bytes.Defs
public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Codec.Defs
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Codec.Thms
import Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Optional.Chunk.Bytes.Unique

/-! Uniqueness of optional V2 PLAIN INT32 slots from serialized chunk bytes. -/

public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.OptionalChunk

open Silmaril.Formats.Compression
open Silmaril.Formats.Parquet.PageBody

/-- The source span fixes the frames. Lawfulness of the effective codec for
both V2 flags fixes the ordered nullable slots, even without a shared row count. -/
theorem ChunkBytes.unique_of_lawful {t : Lossless.Table Lossless.Bytes Int} {codecId : Int}
    {framing : Page.Limits} {source : Silmaril.Formats.Bytes} {chunk : Footer.Span}
    {n m : Nat} {xs ys : List (Option Int32)}
    (h : ChunkBytes t codecId framing source chunk n xs)
    (k : ChunkBytes t codecId framing source chunk m ys)
    (law : ∀ flag, (t.interpret (ScalarPage.v2Codec codecId (some flag))).Lawful) : xs = ys :=
  Proofs.Formats.Parquet.FlatColumn.Expanded.Optional.Chunk.Bytes.Unique.unique_of_lawful h k law

/-- Default-table specialization for UNCOMPRESSED (0), GZIP (2) and legacy
Hadoop-framed LZ4 (5). The codec ID is an input to both witnesses. -/
theorem ChunkBytes.unique (codec : RequiredChunk.ChunkCodec)
    {framing : Page.Limits} {source : Silmaril.Formats.Bytes} {chunk : Footer.Span}
    {n m : Nat} {xs ys : List (Option Int32)}
    (h : ChunkBytes table codec.id framing source chunk n xs)
    (k : ChunkBytes table codec.id framing source chunk m ys) : xs = ys :=
  h.unique_of_lawful k codec.lawful

end Silmaril.Formats.Parquet.FlatColumn.Expanded.OptionalChunk
