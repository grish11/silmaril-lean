module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Gzip.Groups.Thms
public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Gzip.Examples
import Silmaril.Formats.Parquet.Footer.Validation.Thms
import Silmaril.Formats.Parquet.Footer.Validation.ListNames.Thms
import Silmaril.Formats.Parquet.FlatInt32Writer.Defs
import all Batteries.Data.Except
import all Silmaril.Formats.Parquet.FlatColumn.Defs
import all Silmaril.Formats.Parquet.Snapshot.Defs
import all Silmaril.Formats.Parquet.Footer.Metadata.Defs
import all Silmaril.Formats.Parquet.Footer.Validation.Defs
import all Silmaril.Formats.ThriftCompact.Traversal.Defs

/-! Two equal-sized row groups of one required GZIP column. Only the footer
and its length word differ from the synthetic mixed-page file. -/

public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk.TwoGroupExamples

open Page.HeaderWire
open PageBody (table)
open MixedGzipExamples (first second leaf expected)

/-- The footer selects a compressed page at [4, 52) and a raw page at [52, 84)
as separate two-row groups. The stored and expanded sizes include the headers. -/
@[expose] def footerBytes : List UInt8 :=
  [21, 4, 25, 44, 72, 6, 115, 99, 104, 101, 109, 97, 21, 2, 0,
   21, 2, 37, 0, 24, 1, 120, 0, 22, 8, 25, 44,
   25, 28, 38, 0, 28, 21, 2, 25, 37, 0, 6, 25, 24, 1, 120, 21, 4,
   22, 4, 22, 60, 22, 96, 38, 8, 0, 0, 22, 60, 22, 4, 0,
   25, 28, 38, 0, 28, 21, 2, 25, 37, 0, 6, 25, 24, 1, 120, 21, 4,
   22, 4, 22, 64, 22, 64, 38, 104, 0, 0, 22, 64, 22, 4, 0, 0]

@[expose] def source : Silmaril.Formats.Bytes := .ofList <|
  MixedGzipExamples.source.toList.take 84 ++ footerBytes ++ [92, 0, 0, 0, 0x50, 0x41, 0x52, 0x31]

@[expose] def firstSlots : List (Option Int32) := [some 1, some (-1)]
@[expose] def secondSlots : List (Option Int32) := [some 2, some (-2)]

private theorem headers :
    HeaderV2Wire {} (sourceSlice source 4 26) first.value ∧
    HeaderV2Wire {} (sourceSlice source 52 76) second.value := by
  have a : sourceSlice source 4 26 = sourceSlice MixedGzipExamples.source 4 26 := by decide +kernel
  have b : sourceSlice source 52 76 = sourceSlice MixedGzipExamples.source 52 76 := by decide +kernel
  rw [a, b]
  cases MixedGzipExamples.frames.2.2.2 with
  | cons f next =>
    cases next with
    | cons g _ => exact ⟨f.headerWire, g.headerWire⟩

theorem firstChunk : ChunkBytes table 2 {} source ⟨4, 52⟩ 2 firstSlots := by
  refine ⟨[first], [firstSlots], ?_, .cons ?_ .nil, rfl, by decide⟩
  · exact ⟨by decide, by decide +kernel, by decide,
      .cons ⟨⟨by decide, rfl, by decide, rfl, rfl, by decide⟩, headers.1, by decide⟩ (.nil 52)⟩
  · have body : (frameBody source first).toList =
        (frameBody MixedGzipExamples.source first).toList := by decide +kernel
    unfold FramePage
    rw [body]
    exact (List.forall₂_cons.mp MixedGzipExamples.pages).1

theorem secondChunk : ChunkBytes table 2 {} source ⟨52, 84⟩ 2 secondSlots := by
  refine ⟨[second], [secondSlots], ?_, .cons ?_ .nil, rfl, by decide⟩
  · exact ⟨by decide, by decide +kernel, by decide,
      .cons ⟨⟨by decide, rfl, by decide, rfl, rfl, by decide⟩, headers.2, by decide⟩ (.nil 84)⟩
  · have body : (frameBody source second).toList =
        (frameBody MixedGzipExamples.source second).toList := by decide +kernel
    unfold FramePage
    rw [body]
    exact (List.forall₂_cons.mp (List.forall₂_cons.mp MixedGzipExamples.pages).2).1

@[expose] def column (offset stored expanded : Int) : Footer.ColumnChunk :=
  { MixedGzipExamples.column with metadata := { MixedGzipExamples.column.metadata with
      dataPageOffset := offset, totalCompressedSize := stored, totalUncompressedSize := expanded,
      numValues := 2 } }

@[expose] def group1 : Footer.RowGroup := ⟨[column 4 48 30], 30, 2, none, none⟩
@[expose] def group2 : Footer.RowGroup := ⟨[column 52 32 32], 32, 2, none, none⟩

@[expose] def metadata : Footer.Metadata :=
  { MixedGzipExamples.metadata with rowGroups := [group1, group2] }

theorem footer : Footer.readFooter {} source = .ok (⟨84, 176⟩, metadata) := by
  decide +kernel

private theorem valid : Footer.validate 84 32 metadata = .ok () := by
  unfold Footer.validate Footer.schemaLeaves
  rw [Footer.ListNames.schemaLeavesWith_eq]
  decide +kernel

def snapshot : Snapshot.Checked := ⟨source, ⟨84, 176⟩, metadata, #[group1, group2], false, false⟩

theorem checked : Snapshot.check (Failure := Unit) {} source = .ok snapshot := by
  rw [Snapshot.check, footer]
  simp only [Except.mapError, bind, Except.bind, valid]
  rfl

def binding : Binding snapshot ⟨"x", .int32, .required⟩ :=
  ⟨0, leaf, rfl, rfl, rfl, rfl⟩

theorem bound : bindColumn snapshot ⟨"x", .int32, .required⟩ = .ok binding := by
  rfl

theorem selected : GzipColumn {} binding [firstSlots, secondSlots] expected where
  schema := ⟨_, rfl, rfl⟩
  declared := Footer.validate_signed_rowCounts valid
  groups := .cons ⟨column 4 48 30, _, rfl, rfl, firstChunk, rfl, rfl, by decide, rfl, rfl, rfl, rfl⟩
    (.cons ⟨column 52 32 32, _, rfl, rfl, secondChunk, rfl, rfl, by decide, rfl, rfl, rfl, rfl⟩ .nil)
  ordered := rfl

/-- No alternative segmentation or column order satisfies this binding. -/
theorem selected_iff (parts : List (List (Option Int32))) (slots : List (Option Int32)) :
    GzipColumn {} binding parts slots ↔ parts = [firstSlots, secondSlots] ∧ slots = expected := by
  refine ⟨fun h => h.unique selected, ?_⟩
  rintro ⟨rfl, rfl⟩
  exact selected

theorem counts :
    [(firstSlots.length : Int), (secondSlots.length : Int)] = [group1.numRows, group2.numRows] ∧
    (expected.length : Int) = metadata.numRows := by
  exact selected.counts

/-- Swapping the groups keeps both signed counts and the file count.
Even allowing arbitrary group boundaries cannot admit the reordered column. -/
theorem rejects_swapped :
    (secondSlots.length : Int) = group1.numRows ∧ (firstSlots.length : Int) = group2.numRows ∧
    ((secondSlots ++ firstSlots).length : Int) = metadata.numRows ∧
    ¬ ∃ parts, GzipColumn {} binding parts (secondSlots ++ firstSlots) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rintro ⟨_, h⟩
  exact (by decide : secondSlots ++ firstSlots ≠ expected) (h.unique selected).2

end Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk.TwoGroupExamples
