module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Optional.Chunk.Bytes.Selected.Defs
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Selected.Thms
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Codec.Thms
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Optional.Chunk.Bytes.Unique.Thms
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Optional.Chunk.Thms

/-! Agreement and uniqueness for one footer-selected nullable column. -/

public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.OptionalChunk

variable {snapshot : Snapshot.Checked} {name : String} {framing : Page.Limits}
  {binding : Binding snapshot ⟨name, .int32, .optional⟩} {codec : RequiredChunk.ChunkCodec}
  {group : Footer.RowGroup} {column : Footer.ColumnChunk} {chunk : Footer.Span}
  {slots : List (Option Int32)}

theorem SelectedChunk.extent (h : SelectedChunk codec framing binding group column chunk slots) :
    (chunk.start : Int) = column.metadata.dataPageOffset ∧
    (chunk.stop : Int) = column.metadata.dataPageOffset + column.metadata.totalCompressedSize ∧
    4 ≤ chunk.start ∧ chunk.start < chunk.stop ∧ chunk.stop ≤ snapshot.footer.start :=
  h.toSingleInt32Column.extent

/-- Every slot counts as a row, including each null. -/
theorem SelectedChunk.agrees (h : SelectedChunk codec framing binding group column chunk slots) :
    binding.columnOrdinal = 0 ∧ column.metadata.pathInSchema = [name] ∧
      (slots.length : Int) = snapshot.metadata.numRows ∧
      (slots.length : Int) = group.numRows ∧ (slots.length : Int) = column.metadata.numValues := by
  obtain ⟨_, _, _, _, _, _, _, _, count⟩ := h.bytes
  exact h.toSingleInt32Column.agrees count

/-- The serialized page headers account for the total slots and the nulls within them. -/
theorem SelectedChunk.page_counts (h : SelectedChunk codec framing binding group column chunk slots) :
    ∃ frames metas, Page.HeaderWire.ChunkFrames framing snapshot.bytes chunk frames ∧
      List.Forall₂ (fun (f : Page.Frame) m => pageMeta f.value = some m) frames metas ∧
      slots.length = (metas.map (·.counts.numValues)).sum ∧
      slots.count none = (metas.map (·.counts.nulls)).sum := by
  obtain ⟨fs, wire, pages⟩ := h.bytes
  obtain ⟨ms, projected, count, total, nulls, _⟩ := chunk_counts pages
  exact ⟨fs, ms, wire, projected, count.trans total.symm, nulls⟩

/-- Even with independently supplied bindings, the footer fixes the codec
and the chunk bytes fix every nullable slot in order. -/
theorem SelectedChunk.unique {b : Binding snapshot ⟨name, .int32, .optional⟩}
    {other : RequiredChunk.ChunkCodec} {g : Footer.RowGroup} {c : Footer.ColumnChunk} {s : Footer.Span}
    {xs : List (Option Int32)} (h : SelectedChunk codec framing binding group column chunk slots)
    (k : SelectedChunk other framing b g c s xs) : codec = other ∧ slots = xs := by
  obtain ⟨rfl, rfl, rfl⟩ := h.toSingleInt32Column.location k.toSingleInt32Column
  cases RequiredChunk.ChunkCodec.id_injective (h.pinned.symm.trans k.pinned)
  exact ⟨rfl, ChunkBytes.unique codec h.bytes k.bytes⟩

end Silmaril.Formats.Parquet.FlatColumn.Expanded.OptionalChunk
