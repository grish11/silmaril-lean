module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Gzip.Pair.Groups.Thms
public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Gzip.Pair.Examples
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Thms
import Silmaril.Formats.Parquet.Footer.Validation.Thms
import Silmaril.Formats.Parquet.Footer.Validation.ListNames.Thms
import Silmaril.Formats.Parquet.FlatInt32Writer.Defs
import all Batteries.Data.Except
import all Silmaril.Formats.Parquet.FlatColumn.Defs
import all Silmaril.Formats.Parquet.Snapshot.Defs
import all Silmaril.Formats.Parquet.Footer.Metadata.Defs
import all Silmaril.Formats.Parquet.Footer.Validation.Defs
import all Silmaril.Formats.ThriftCompact.Traversal.Defs

/-! A separate two-column, two-group file. The second group stores copies
of the first group's pages in the opposite order under the same names. -/

public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk.PairGroupsExamples

open Page.HeaderWire
open PageBody (table)
open TwoColumnExamples (xs ys xColumn yColumn yLeaf)

/-- Four rows, two groups and four separate chunks. All four declare GZIP. -/
@[expose] def footerBytes : List UInt8 :=
  [21, 4, 25, 60, 72, 6, 115, 99, 104, 101, 109, 97, 21, 4, 0,
   21, 2, 37, 0, 24, 1, 120, 0, 21, 2, 37, 0, 24, 1, 121, 0,
   22, 8, 25, 44, 25, 44,
   38, 0, 28, 21, 2, 25, 37, 0, 6, 25, 24, 1, 120, 21, 4, 22, 4, 22, 60, 22, 96, 38, 8, 0, 0,
   38, 0, 28, 21, 2, 25, 37, 0, 6, 25, 24, 1, 121, 21, 4, 22, 4, 22, 64, 22, 64, 38, 104, 0, 0,
   22, 124, 22, 4, 0, 25, 44,
   38, 0, 28, 21, 2, 25, 37, 0, 6, 25, 24, 1, 120, 21, 4, 22, 4, 22, 64, 22, 64, 38, 168, 1, 0, 0,
   38, 0, 28, 21, 2, 25, 37, 0, 6, 25, 24, 1, 121, 21, 4, 22, 4, 22, 60, 22, 96, 38, 232, 1, 0, 0,
   22, 124, 22, 4, 0, 0]

@[expose] def source : Silmaril.Formats.Bytes := .ofList <|
  let original := MixedGzipExamples.source
  original.toList.take 84 ++ sourceSlice original 52 84 ++ sourceSlice original 4 52 ++
    footerBytes ++ [152, 0, 0, 0, 0x50, 0x41, 0x52, 0x31]

private theorem firstX : ChunkBytes table 2 {} source ⟨4, 52⟩ 2 (xs.map some) :=
  TwoColumnExamples.xChunk.of_prefix_eq (by decide +kernel)

private theorem firstY : ChunkBytes table 2 {} source ⟨52, 84⟩ 2 (ys.map some) :=
  TwoColumnExamples.yChunk.of_prefix_eq (by decide +kernel)

private def raw : Page.Frame := ⟨MixedGzipExamples.second.value, ⟨84, 108⟩, ⟨108, 116⟩⟩
private def compressed : Page.Frame := ⟨MixedGzipExamples.first.value, ⟨116, 138⟩, ⟨138, 164⟩⟩

private theorem headers :
    HeaderV2Wire {} (sourceSlice source 84 108) raw.value ∧
    HeaderV2Wire {} (sourceSlice source 116 138) compressed.value := by
  have a : sourceSlice source 84 108 = sourceSlice MixedGzipExamples.source 52 76 := by decide +kernel
  have b : sourceSlice source 116 138 = sourceSlice MixedGzipExamples.source 4 26 := by decide +kernel
  rw [a, b]
  cases MixedGzipExamples.frames.2.2.2 with
  | cons f next =>
    cases next with
    | cons g _ => exact ⟨g.headerWire, f.headerWire⟩

private theorem secondX : ChunkBytes table 2 {} source ⟨84, 116⟩ 2 (ys.map some) := by
  refine ⟨[raw], [ys.map some], ?_, .cons ?_ .nil, rfl, by decide⟩
  · exact ⟨by decide, by decide +kernel, by decide,
      .cons ⟨⟨by decide, rfl, by decide, rfl, rfl, by decide⟩, headers.1, by decide⟩ (.nil 116)⟩
  · have body : (frameBody source raw).toList =
        (frameBody MixedGzipExamples.source MixedGzipExamples.second).toList := by decide +kernel
    unfold FramePage
    rw [body]
    exact (List.forall₂_cons.mp (List.forall₂_cons.mp MixedGzipExamples.pages).2).1

private theorem secondY : ChunkBytes table 2 {} source ⟨116, 164⟩ 2 (xs.map some) := by
  refine ⟨[compressed], [xs.map some], ?_, .cons ?_ .nil, rfl, by decide⟩
  · exact ⟨by decide, by decide +kernel, by decide,
      .cons ⟨⟨by decide, rfl, by decide, rfl, rfl, by decide⟩, headers.2, by decide⟩ (.nil 164)⟩
  · have body : (frameBody source compressed).toList =
        (frameBody MixedGzipExamples.source MixedGzipExamples.first).toList := by decide +kernel
    unfold FramePage
    rw [body]
    exact (List.forall₂_cons.mp MixedGzipExamples.pages).1

@[expose] def x2 : Footer.ColumnChunk := TwoGroupExamples.column 84 32 32
@[expose] def y2 : Footer.ColumnChunk :=
  let c := TwoGroupExamples.column 116 48 30
  { c with metadata := { c.metadata with pathInSchema := ["y"] } }

@[expose] def group2 : Footer.RowGroup := ⟨[x2, y2], 62, 2, none, none⟩

@[expose] def metadata : Footer.Metadata :=
  { TwoColumnExamples.metadata with numRows := 4, rowGroups := [TwoColumnExamples.group, group2] }

theorem footer : Footer.readFooter {} source = .ok (⟨164, 316⟩, metadata) := by
  decide +kernel

private theorem valid : Footer.validate 164 32 metadata = .ok () := by
  unfold Footer.validate Footer.schemaLeaves
  rw [Footer.ListNames.schemaLeavesWith_eq]
  decide +kernel

def snapshot : Snapshot.Checked :=
  ⟨source, ⟨164, 316⟩, metadata, #[TwoColumnExamples.group, group2], false, false⟩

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

@[expose] def expected : List (Int32 × Int32) := [(1, 2), (-1, -2), (2, 1), (-2, -1)]

theorem selected : GzipPairGroups {} xCol yCol [xs.zip ys, ys.zip xs] expected where
  distinct := by decide
  schema := ⟨_, rfl, rfl⟩
  declared := Footer.validate_signed_rowCounts valid
  groups := by
    refine .cons ⟨xs, ys, ?_, rfl⟩ (.cons ⟨ys, xs, ?_, rfl⟩ .nil)
    · exact ⟨xColumn, yColumn, ⟨4, 52⟩, ⟨52, 84⟩, rfl,
        ⟨rfl, firstX, rfl, rfl, by decide, rfl, rfl, rfl, rfl⟩,
        ⟨rfl, firstY, rfl, rfl, by decide, rfl, rfl, rfl, rfl⟩, .inl (by decide)⟩
    · exact ⟨x2, y2, ⟨84, 116⟩, ⟨116, 164⟩, rfl,
        ⟨rfl, secondX, rfl, rfl, by decide, rfl, rfl, rfl, rfl⟩,
        ⟨rfl, secondY, rfl, rfl, by decide, rfl, rfl, rfl, rfl⟩, .inl (by decide)⟩
  ordered := rfl

theorem rows_iff (rows : List (Int32 × Int32)) :
    (∃ parts, GzipPairGroups {} xCol yCol parts rows) ↔ rows = expected := by
  refine ⟨fun ⟨_, h⟩ => (h.unique selected).2, ?_⟩
  rintro rfl
  exact ⟨_, selected⟩

/-- Exchange just the y segments. Even allowing different group boundaries,
the unchanged x projection and all three counts cannot admit these rows. -/
theorem rejects_swapped_y :
    let swapped := [xs.zip xs, ys.zip ys]
    swapped.flatten.map Prod.fst = expected.map Prod.fst ∧
    swapped.map (fun p => (p.length : Int)) = metadata.rowGroups.map Footer.RowGroup.numRows ∧
    (swapped.flatten.length : Int) = metadata.numRows ∧
    ¬ ∃ parts, GzipPairGroups {} xCol yCol parts swapped.flatten := by
  dsimp only
  rw [rows_iff]
  decide

end Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk.PairGroupsExamples
