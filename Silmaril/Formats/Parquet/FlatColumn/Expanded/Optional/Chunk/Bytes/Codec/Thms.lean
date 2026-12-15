module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Optional.Chunk.Bytes.Codec.Defs
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Codec.Thms
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Optional.Chunk.Bytes.Unique.Thms
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Optional.Chunk.Thms

public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.OptionalChunk

variable {snapshot : Snapshot.Checked} {name : String} {framing : Page.Limits}
  {binding b : Binding snapshot ⟨name, .int32, .optional⟩} {group : Footer.RowGroup}
  {column : Footer.ColumnChunk} {codec other : RequiredChunk.ChunkCodec} {s t : Footer.Span}
  {xs ys : List (Option Int32)}

theorem CodecChunk.pinned (h : CodecChunk codec framing binding group column s xs) :
    column.metadata.codec = codec.id := h.2.2.2.2.2.1

/-- Nulls contribute to the group's row count. -/
theorem CodecChunk.length (h : CodecChunk codec framing binding group column s xs) :
    xs.length = group.numRows.toNat := by
  obtain ⟨_, _, _, _, _, _, _, _, count⟩ := h.2.1
  exact count

/-- The serialized page headers account for the total slots and the nulls within them. -/
theorem CodecChunk.page_counts (h : CodecChunk codec framing binding group column s xs) :
    ∃ frames metas, Page.HeaderWire.ChunkFrames framing snapshot.bytes s frames ∧
      List.Forall₂ (fun (f : Page.Frame) m => pageMeta f.value = some m) frames metas ∧
      xs.length = (metas.map (·.counts.numValues)).sum ∧
      xs.count none = (metas.map (·.counts.nulls)).sum := by
  obtain ⟨fs, wire, pages⟩ := h.2.1
  obtain ⟨ms, projected, count, total, nulls, _⟩ := chunk_counts pages
  exact ⟨fs, ms, wire, projected, count.trans total.symm, nulls⟩

theorem CodecChunk.unique (h : CodecChunk codec framing binding group column s xs)
    (k : CodecChunk other framing b group column t ys) : xs = ys := by
  cases RequiredChunk.ChunkCodec.id_injective (h.pinned.symm.trans k.pinned)
  cases Option.some.inj (h.1.symm.trans k.1)
  exact ChunkBytes.unique codec h.2.1 k.2.1

end Silmaril.Formats.Parquet.FlatColumn.Expanded.OptionalChunk
