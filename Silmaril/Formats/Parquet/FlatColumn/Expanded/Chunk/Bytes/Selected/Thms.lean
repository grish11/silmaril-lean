module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Selected.Defs
import Silmaril.Formats.Parquet.Footer.Thms
import Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Selected

/-! Metadata agreement for the sole required V2 PLAIN INT32 column. -/

public section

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
    4 ≤ chunk.start ∧ chunk.start < chunk.stop ∧ chunk.stop ≤ snapshot.footer.start := by
  apply Footer.checkDataSpan_some_iff.mp
  simpa [Page.columnSpan, h.dictionary] using h.span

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

end Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk
