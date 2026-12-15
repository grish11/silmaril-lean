module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Gzip.Pair.Thms
public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Gzip.Groups.Examples
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Thms
import Silmaril.Formats.Parquet.Footer.Validation.ListNames.Thms
import Silmaril.Formats.Parquet.FlatInt32Writer.Defs
import all Batteries.Data.Except
import all Silmaril.Formats.Parquet.FlatColumn.Defs
import all Silmaril.Formats.Parquet.Snapshot.Defs
import all Silmaril.Formats.Parquet.Footer.Metadata.Defs
import all Silmaril.Formats.Parquet.Footer.Validation.Defs
import all Silmaril.Formats.ThriftCompact.Traversal.Defs

/-! A separate 185-byte file with two required columns in one row group.
The data are the existing compressed and raw pages. The new footer selects
them by distinct names and positions. -/

public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk.TwoColumnExamples

/-- Both columns declare GZIP. The chunks occupy [4, 52) and [52, 84). -/
@[expose] def footerBytes : List UInt8 :=
  [21, 4, 25, 60, 72, 6, 115, 99, 104, 101, 109, 97, 21, 4, 0,
   21, 2, 37, 0, 24, 1, 120, 0, 21, 2, 37, 0, 24, 1, 121, 0,
   22, 4, 25, 28, 25, 44,
   38, 0, 28, 21, 2, 25, 37, 0, 6, 25, 24, 1, 120, 21, 4, 22, 4, 22, 60, 22, 96, 38, 8, 0, 0,
   38, 0, 28, 21, 2, 25, 37, 0, 6, 25, 24, 1, 121, 21, 4, 22, 4, 22, 64, 22, 64, 38, 104, 0, 0,
   22, 124, 22, 4, 0, 0]

@[expose] def source : Silmaril.Formats.Bytes := .ofList <|
  MixedGzipExamples.source.toList.take 84 ++ footerBytes ++ [93, 0, 0, 0, 0x50, 0x41, 0x52, 0x31]

@[expose] def xs : List Int32 := [1, -1]
@[expose] def ys : List Int32 := [2, -2]
@[expose] def expected : List (Int32 × Int32) := [(1, 2), (-1, -2)]

theorem xChunk : ChunkBytes PageBody.table 2 {} source ⟨4, 52⟩ 2 (xs.map some) :=
  TwoGroupExamples.firstChunk.of_prefix_eq (by decide +kernel)

theorem yChunk : ChunkBytes PageBody.table 2 {} source ⟨52, 84⟩ 2 (ys.map some) :=
  TwoGroupExamples.secondChunk.of_prefix_eq (by decide +kernel)

@[expose] def xColumn : Footer.ColumnChunk := TwoGroupExamples.column 4 48 30
@[expose] def yColumn : Footer.ColumnChunk :=
  let c := TwoGroupExamples.column 52 32 32
  { c with metadata := { c.metadata with pathInSchema := ["y"] } }

@[expose] def group : Footer.RowGroup := ⟨[xColumn, yColumn], 62, 2, none, none⟩

@[expose] def yLeaf : Footer.SchemaElement := { MixedGzipExamples.leaf with name := "y" }

@[expose] def metadata : Footer.Metadata :=
  ⟨2, [⟨none, none, none, "schema", some 2⟩, MixedGzipExamples.leaf, yLeaf], 2, [group], none⟩

theorem footer : Footer.readFooter {} source = .ok (⟨84, 177⟩, metadata) := by
  decide +kernel

private theorem valid : Footer.validate 84 32 metadata = .ok () := by
  unfold Footer.validate Footer.schemaLeaves
  rw [Footer.ListNames.schemaLeavesWith_eq]
  decide +kernel

def snapshot : Snapshot.Checked := ⟨source, ⟨84, 177⟩, metadata, #[group], false, false⟩

theorem checked : Snapshot.check (Failure := Unit) {} source = .ok snapshot := by
  rw [Snapshot.check, footer]
  simp only [Except.mapError, bind, Except.bind, valid]
  rfl

def xCol : Binding snapshot ⟨"x", .int32, .required⟩ := ⟨0, MixedGzipExamples.leaf, rfl, rfl, rfl, rfl⟩
def yCol : Binding snapshot ⟨"y", .int32, .required⟩ := ⟨1, yLeaf, rfl, rfl, rfl, rfl⟩

theorem bound :
    bindColumn snapshot ⟨"x", .int32, .required⟩ = .ok xCol ∧
    bindColumn snapshot ⟨"y", .int32, .required⟩ = .ok yCol := by
  exact ⟨rfl, rfl⟩

theorem selected : GzipPair {} xCol yCol group xs ys expected where
  distinct := by decide
  schema := ⟨_, rfl, rfl⟩
  groups := rfl
  nonnegative := by decide
  fileRows := rfl
  columns := ⟨xColumn, yColumn, ⟨4, 52⟩, ⟨52, 84⟩, rfl,
    ⟨rfl, xChunk, rfl, rfl, by decide, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, yChunk, rfl, rfl, by decide, rfl, rfl, rfl, rfl⟩, .inl (by decide)⟩
  paired := rfl

/-- The bindings fix the rows without specifying any intermediate observations. -/
theorem rows_iff (rows : List (Int32 × Int32)) :
    (∃ g a b, GzipPair {} xCol yCol g a b rows) ↔ rows = expected := by
  refine ⟨fun ⟨_, _, _, h⟩ => (h.unique selected).2.2, ?_⟩
  rintro rfl
  exact ⟨group, xs, ys, selected⟩

/-- Switching the column values under fixed names preserves the count. -/
theorem rejects_swapped :
    ((ys.zip xs).length : Int) = group.numRows ∧
    ¬ ∃ g a b, GzipPair {} xCol yCol g a b (ys.zip xs) := by
  rw [rows_iff]
  decide

/-- Reversing only y preserves both column lengths and all their values. -/
theorem rejects_reversed_y :
    ((xs.zip ys.reverse).length : Int) = group.numRows ∧
    ¬ ∃ g a b, GzipPair {} xCol yCol g a b (xs.zip ys.reverse) := by
  rw [rows_iff]
  decide

end Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk.TwoColumnExamples
