module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Selected.Defs
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Thms
import Silmaril.Formats.Parquet.Footer.Thms
import Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Selected

/-! Singleton footer selection and agreement for the required V2 PLAIN INT32 column. -/

public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.SingleInt32Column

variable {snapshot : Snapshot.Checked} {name : String} {layout : Layout}
  {binding : Binding snapshot ⟨name, .int32, layout⟩}
  {group : Footer.RowGroup} {column : Footer.ColumnChunk} {chunk : Footer.Span}

/-- The snapshot fixes the group, column and span. -/
theorem location {b : Binding snapshot ⟨name, .int32, layout⟩}
    {g : Footer.RowGroup} {c : Footer.ColumnChunk} {s : Footer.Span}
    (h : SingleInt32Column binding group column chunk) (k : SingleInt32Column b g c s) :
    group = g ∧ column = c ∧ chunk = s := by
  cases Option.some.inj (h.groupAt.symm.trans k.groupAt)
  cases (List.cons.inj (h.columns.symm.trans k.columns)).1
  exact ⟨rfl, rfl, Option.some.inj (h.span.symm.trans k.span)⟩

theorem extent (h : SingleInt32Column binding group column chunk) :
    (chunk.start : Int) = column.metadata.dataPageOffset ∧
    (chunk.stop : Int) = column.metadata.dataPageOffset + column.metadata.totalCompressedSize ∧
    4 ≤ chunk.start ∧ chunk.start < chunk.stop ∧ chunk.stop ≤ snapshot.footer.start := by
  apply Footer.checkDataSpan_some_iff.mp
  simpa [Page.columnSpan, h.dictionary] using h.span

/-- Recover the ordinal, path and signed counts from an observed length. -/
theorem agrees {n : Nat} (h : SingleInt32Column binding group column chunk) (count : n = group.numRows.toNat) :
    binding.columnOrdinal = 0 ∧ column.metadata.pathInSchema = [name] ∧
      (n : Int) = snapshot.metadata.numRows ∧ (n : Int) = group.numRows ∧
      (n : Int) = column.metadata.numValues :=
  Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Selected.metadata_agrees h count

end Silmaril.Formats.Parquet.FlatColumn.Expanded.SingleInt32Column

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk

open Silmaril.Formats.Compression

variable {t : Lossless.Table Lossless.Bytes Int} {snapshot : Snapshot.Checked} {name : String}
  {binding : Binding snapshot ⟨name, .int32, .required⟩}
  {group : Footer.RowGroup} {column : Footer.ColumnChunk} {chunk : Footer.Span}
  {slots : List (Option Int32)}

/-- The chunk begins at the declared data offset and occupies exactly the
declared compressed size before the footer. -/
theorem SelectedChunk.extent {framing : Page.Limits}
    (h : SelectedChunk t framing binding group column chunk slots) :
    (chunk.start : Int) = column.metadata.dataPageOffset ∧
    (chunk.stop : Int) = column.metadata.dataPageOffset + column.metadata.totalCompressedSize ∧
    4 ≤ chunk.start ∧ chunk.start < chunk.stop ∧ chunk.stop ≤ snapshot.footer.start :=
  h.toSingleInt32Column.extent

/-- One present value per observed row, in slot order. The counts agree as
signed integers with all three declarations in the footer. -/
theorem SelectedChunk.agrees {framing : Page.Limits}
    (h : SelectedChunk t framing binding group column chunk slots) :
    binding.columnOrdinal = 0 ∧ column.metadata.pathInSchema = [name] ∧
    ∃ rows : List Int32, slots = rows.map some ∧
      (rows.length : Int) = snapshot.metadata.numRows ∧
      (rows.length : Int) = group.numRows ∧ (rows.length : Int) = column.metadata.numValues :=
  Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Selected.agrees h

/-- The existing column contract with declarative page evidence. In particular,
the parsed frames' declared slot counts sum to the footer group count. -/
theorem SelectedChunk.columnWire {limits : Limits} {codec : CodecProfile}
    (h : SelectedChunk t limits.framing binding group column chunk slots)
    (id : column.metadata.codec = codec.id) :
    ColumnWireWith codec binding limits (fun m => FramePage t m.codec) 0 group slots :=
  Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Selected.columnWire h id

/-- For the same binding, the footer fixes the group, column and chunk.
If the pages are uncompressed, the ordered observation is unique. -/
theorem SelectedChunk.unique_uncompressed {framing : Page.Limits}
    {group' : Footer.RowGroup} {column' : Footer.ColumnChunk} {chunk' : Footer.Span}
    {slots' : List (Option Int32)}
    (h : SelectedChunk PageBody.table framing binding group column chunk slots)
    (k : SelectedChunk PageBody.table framing binding group' column' chunk' slots')
    (raw : UncompressedPages framing snapshot.bytes chunk) : slots = slots' := by
  obtain ⟨rfl, rfl, rfl⟩ := h.toSingleInt32Column.location k.toSingleInt32Column
  exact h.bytes.unique_uncompressed k.bytes raw

end Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk
