module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Selected.Thms
public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Examples
-- Use the writer's decidable equality for all represented fields of the typed footer.
import Silmaril.Formats.Parquet.FlatInt32Writer.Defs
import all Batteries.Data.Except
import Silmaril.Formats.Parquet.Footer.Validation.ListNames.Thms
import all Silmaril.Formats.Parquet.FlatColumn.Defs
import all Silmaril.Formats.Parquet.Snapshot.Defs
import all Silmaril.Formats.Parquet.Footer.Metadata.Defs
import all Silmaril.Formats.Parquet.Footer.Validation.Defs
import all Silmaril.Formats.ThriftCompact.Traversal.Defs

/-! Footer selection on the unchanged 226-byte `ChunkExamples.source`.
The column declares GZIP. All three V2 pages set `is_compressed = false`. -/

public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk.SelectedExamples

open ChunkExamples (source expected)
open PageBody (table)

@[expose] def leaf : Footer.SchemaElement := ⟨some .int32, none, some .required, "x", none⟩

@[expose] def column : Footer.ColumnChunk :=
  { fileOffset := 0
    metadata := {
      physicalType := .int32, encodings := [3, 0], pathInSchema := ["x"], codec := 2,
      numValues := 6, totalUncompressedSize := 96, totalCompressedSize := 96, dataPageOffset := 4,
      indexPageOffset := none, dictionaryPageOffset := none,
      bloomFilterOffset := none, bloomFilterLength := none }
    offsetIndexOffset := none, offsetIndexLength := none,
    columnIndexOffset := none, columnIndexLength := none }

@[expose] def group : Footer.RowGroup := ⟨[column], 96, 6, some 4, some 96⟩

@[expose] def metadata : Footer.Metadata :=
  ⟨2, [⟨none, none, some .required, "schema", some 1⟩, leaf],
    6, [group], some "parquet-cpp-arrow version 26.0.1"⟩

theorem footer : Footer.readFooter {} source = .ok (⟨100, 218⟩, metadata) := by
  decide +kernel

private theorem valid : Footer.validate 100 32 metadata = .ok () := by
  unfold Footer.validate Footer.schemaLeaves
  rw [Footer.ListNames.schemaLeavesWith_eq]
  decide +kernel

def snapshot : Snapshot.Checked := ⟨source, ⟨100, 218⟩, metadata, #[group], false, false⟩

theorem checked : Snapshot.check (Failure := Unit) {} source = .ok snapshot := by
  rw [Snapshot.check, footer]
  simp only [Except.mapError, bind, Except.bind, valid]
  rfl

def binding : Binding snapshot ⟨"x", .int32, .required⟩ :=
  ⟨0, leaf, rfl, rfl, rfl, rfl⟩

theorem bound : bindColumn snapshot ⟨"x", .int32, .required⟩ = .ok binding := by
  rfl

theorem selected : SelectedChunk table {} binding group column ⟨4, 100⟩ expected where
  schema := ⟨_, rfl, rfl⟩
  groups := rfl
  groupAt := rfl
  columns := rfl
  path := rfl
  physical := rfl
  plain := by decide
  dictionary := rfl
  indexPage := rfl
  span := rfl
  nonnegative := by decide
  fileRows := rfl
  values := rfl
  bytes := RequiredChunkBytesExamples.chunkBytes

/-- At the span selected by this footer, the checked chunk reader observes
exactly the slots in the independent witness. -/
theorem observed {chunk : Footer.Span}
    (span : Page.columnSpan snapshot.footer.start column.metadata = some chunk) :
    readRequiredV2Chunk PageBody.payload ChunkExamples.limits {} column.metadata.codec
      snapshot.bytes chunk group.numRows.toNat = .ok expected ∧
    SelectedChunk table {} binding group column chunk expected := by
  rw [selected.span] at span
  cases span
  exact ⟨ChunkExamples.read, selected⟩

theorem columnWire :
    ColumnWireWith .gzip binding {} (fun m => FramePage table m.codec) 0 group expected :=
  selected.columnWire rfl

/-- The flags come from the three headers bound to the original source bytes. -/
theorem uncompressed : UncompressedPages {} source ⟨4, 100⟩ :=
  ⟨RequiredChunkBytesExamples.frames, RequiredChunkBytesExamples.chunkFrames, by decide⟩

/-- The footer binding and independent chunk relation determine exactly the
expected column, even without specifying the group, column or chunk span. -/
theorem selected_iff (slots : List (Option Int32)) :
    (∃ g c span, SelectedChunk table {} binding g c span slots) ↔ slots = expected := by
  constructor
  · rintro ⟨_, _, _, h⟩
    exact (selected.unique_uncompressed h uncompressed).symm
  · rintro rfl
    exact ⟨group, column, ⟨4, 100⟩, selected⟩

/-- Exchange the first two values while retaining the other four. -/
@[expose] def swapped : List (Option Int32) := (expected.take 2).reverse ++ expected.drop 2

theorem rejects_swapped : swapped.length = expected.length ∧
    ¬ ∃ g c span, SelectedChunk table {} binding g c span swapped := by
  rw [selected_iff]
  decide

/-- A truncated observation cannot satisfy the relation for this footer. -/
example : ¬ SelectedChunk table {} binding group column ⟨4, 100⟩ (expected.take 5) := by
  intro h
  obtain ⟨_, _, rows, present, _, count, _⟩ := h.agrees
  have length := congrArg List.length present
  simp [expected, group] at length count
  omega

end Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk.SelectedExamples
