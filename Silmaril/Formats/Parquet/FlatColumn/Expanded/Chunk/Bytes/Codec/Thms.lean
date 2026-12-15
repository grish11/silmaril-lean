module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Codec.Defs
public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Thms
import Silmaril.Formats.Compression.Lossless.Codecs.Thms

public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk

open Silmaril.Formats.Compression.Lossless

theorem ChunkCodec.id_injective : Function.Injective ChunkCodec.id := by
  intro a b
  cases a <;> cases b <;> decide

/-- A raw V2 suffix uses identity. Otherwise the footer codec applies. -/
theorem ChunkCodec.lawful (codec : ChunkCodec) (flag : Bool) :
    (PageBody.table.interpret (ScalarPage.v2Codec codec.id (some flag))).Lawful :=
  match flag, codec with
  | false, _ => Codecs.identity_lawful
  | true, .uncompressed => Codecs.identity_lawful
  | true, .gzip => Codecs.gzipFile_lawful
  | true, .lz4Hadoop => Codecs.lz4Hadoop_lawful

variable {snapshot : Snapshot.Checked} {name : String} {framing : Page.Limits}
  {binding : Binding snapshot ⟨name, .int32, .required⟩} {group : Footer.RowGroup}
  {column : Footer.ColumnChunk} {codec other : ChunkCodec} {s t : Footer.Span}

theorem CodecChunk.pinned {slots : List (Option Int32)}
    (h : CodecChunk codec framing binding group column s slots) : column.metadata.codec = codec.id :=
  h.2.2.2.2.2.1

theorem CodecChunk.length {xs : List Int32}
    (h : CodecChunk codec framing binding group column s (xs.map some)) :
    xs.length = group.numRows.toNat := by
  obtain ⟨_, _, _, _, _, count⟩ := h.2.1
  simpa only [List.length_map] using count

/-- The same footer column pins both the codec and the span before
byte-level uniqueness is applied. -/
theorem CodecChunk.unique {b : Binding snapshot ⟨name, .int32, .required⟩} {xs ys : List Int32}
    (h : CodecChunk codec framing binding group column s (xs.map some))
    (k : CodecChunk other framing b group column t (ys.map some)) : xs = ys := by
  cases ChunkCodec.id_injective (h.pinned.symm.trans k.pinned)
  cases Option.some.inj (h.1.symm.trans k.1)
  simpa using congrArg (List.filterMap id) (h.2.1.unique_of_lawful k.2.1 codec.lawful)

end Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk
