module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Mixed.Thms
public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Gzip.Examples
public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Optional.Chunk.Bytes.Selected.Examples
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Thms
import Silmaril.Formats.Parquet.FlatInt32Writer.Defs
import Silmaril.Formats.Parquet.Footer.Validation.ListNames.Thms
import all Batteries.Data.Except
import all Silmaril.Formats.Parquet.FlatColumn.Defs
import all Silmaril.Formats.Parquet.Snapshot.Defs
import all Silmaril.Formats.Parquet.Footer.Metadata.Defs
import all Silmaril.Formats.Parquet.Footer.Validation.Defs
import all Silmaril.Formats.ThriftCompact.Traversal.Defs

/-! A separate file combining the established required GZIP chunk and
the optional codec-0 chunk. Only the footer and trailer are new. -/

public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.MixedPair.Examples

open Page.HeaderWire
open PageBody (table)
open RequiredChunk
open OptionalChunkBytesExamples (header headerBytes header_wire)

/-- Compact metadata for required `x` at [4, 84) and optional `y` at [84, 138). -/
@[expose] def footerBytes : List UInt8 :=
  [21, 4, 25, 60, 72, 6, 115, 99, 104, 101, 109, 97, 21, 4, 0,
   21, 2, 37, 0, 24, 1, 120, 0, 21, 2, 37, 2, 24, 1, 121, 0,
   22, 8, 25, 28, 25, 44,
   38, 0, 28, 21, 2, 25, 37, 0, 6, 25, 24, 1, 120, 21, 4, 22, 8, 22, 124, 22, 160, 1, 38, 8, 0, 0,
   38, 0, 28, 21, 2, 25, 37, 0, 6, 25, 24, 1, 121, 21, 0, 22, 8, 22, 108, 22, 108, 38, 168, 1, 0, 0,
   22, 232, 1, 22, 8, 0, 0]

@[expose] def source : Silmaril.Formats.Bytes := .ofList <|
  MixedGzipExamples.source.toList.take 84 ++ OptionalChunkBytesExamples.sourceList ++
    footerBytes ++ [96, 0, 0, 0, 0x50, 0x41, 0x52, 0x31]

@[expose] def xs : List Int32 := [1, -1, 2, -2]
@[expose] def ys : List (Option Int32) := OptionalChunkBytesExamples.expected
@[expose] def expected : List (Int32 × Option Int32) := [(1, some 5), (-1, none), (2, none), (-2, some 9)]

theorem xBytes : RequiredChunk.ChunkBytes table 2 {} source ⟨4, 84⟩ 4 (xs.map some) :=
  MixedGzipExamples.chunkBytes.of_prefix_eq (by decide +kernel)

private def first : Page.Frame := ⟨header, ⟨84, 105⟩, ⟨105, 111⟩⟩
private def second : Page.Frame := ⟨header, ⟨111, 132⟩, ⟨132, 138⟩⟩

private theorem frames : ChunkFrames {} source ⟨84, 138⟩ [first, second] := by
  have a : sourceSlice source 84 105 = headerBytes := by decide +kernel
  have b : sourceSlice source 111 132 = headerBytes := by decide +kernel
  refine ⟨by decide, by decide +kernel, by decide, ?_⟩
  exact .cons ⟨⟨by decide, rfl, by decide, rfl, rfl, by decide⟩, a ▸ header_wire, by decide⟩ <|
    .cons ⟨⟨by decide, rfl, by decide, rfl, rfl, by decide⟩, b ▸ header_wire, by decide⟩ (.nil 138)

private theorem shifted {f g : Page.Frame} {slots : List (Option Int32)}
    (h : OptionalChunk.FramePage table 0 OptionalChunkBytesExamples.source f slots) (same : g.value = f.value)
    (body : (frameBody source g).toList = (frameBody OptionalChunkBytesExamples.source f).toList) :
    OptionalChunk.FramePage table 0 source g slots := by
  unfold OptionalChunk.FramePage
  rw [same, body]
  exact h

/-- The new source retains the original two nullable page witnesses in order. -/
theorem yBytes : OptionalChunk.ChunkBytes table 0 {} source ⟨84, 138⟩ 4 ys := by
  obtain ⟨_, wire, _, _, _, pages, hp, order, count⟩ := OptionalChunkBytesExamples.chunkBytes
  rw [wire.unique OptionalChunkBytesExamples.chunkFrames] at hp
  refine ⟨_, frames, frames.1, frames.2.1, frames.2.2.2.toChain, pages, ?_, order, count⟩
  cases hp with
  | cons a rest =>
    cases rest with
    | cons b tail =>
      cases tail
      exact .cons (shifted a rfl (by decide +kernel)) (.cons (shifted b rfl (by decide +kernel)) .nil)

@[expose] def yLeaf : Footer.SchemaElement := { OptionalChunk.SelectedExamples.leaf with name := "y" }

@[expose] def yColumn : Footer.ColumnChunk :=
  { OptionalChunk.SelectedExamples.column with
    metadata := { OptionalChunk.SelectedExamples.column.metadata with pathInSchema := ["y"], dataPageOffset := 84 } }

@[expose] def group : Footer.RowGroup := ⟨[MixedGzipExamples.column, yColumn], 116, 4, none, none⟩
@[expose] def metadata : Footer.Metadata :=
  ⟨2, [⟨none, none, none, "schema", some 2⟩, MixedGzipExamples.leaf, yLeaf], 4, [group], none⟩

theorem footer : Footer.readFooter {} source = .ok (⟨138, 234⟩, metadata) := by
  decide +kernel

private theorem valid : Footer.validate 138 32 metadata = .ok () := by
  unfold Footer.validate Footer.schemaLeaves
  rw [Footer.ListNames.schemaLeavesWith_eq]
  decide +kernel

def snapshot : Snapshot.Checked := ⟨source, ⟨138, 234⟩, metadata, #[group], false, false⟩

theorem checked : Snapshot.check (Failure := Unit) {} source = .ok snapshot := by
  rw [Snapshot.check, footer]
  simp only [Except.mapError, bind, Except.bind, valid]
  rfl

def xCol : Binding snapshot ⟨"x", .int32, .required⟩ := ⟨0, MixedGzipExamples.leaf, rfl, rfl, rfl, rfl⟩
def yCol : Binding snapshot ⟨"y", .int32, .optional⟩ := ⟨1, yLeaf, rfl, rfl, rfl, rfl⟩

theorem bound : bindColumn snapshot ⟨"x", .int32, .required⟩ = .ok xCol ∧
    bindColumn snapshot ⟨"y", .int32, .optional⟩ = .ok yCol := ⟨rfl, rfl⟩

theorem chunks : Chunks {} xCol yCol group .gzip .uncompressed xs ys where
  distinct := by decide
  schema := ⟨_, _, rfl, rfl, rfl⟩
  ordinals := ⟨rfl, rfl⟩
  groups := rfl
  groupAt := rfl
  nonnegative := by decide
  fileRows := rfl
  columns := ⟨_, _, ⟨4, 84⟩, ⟨84, 138⟩, rfl, ⟨rfl, xBytes, rfl, rfl, by decide, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, yBytes, rfl, rfl, by decide, rfl, rfl, rfl, rfl⟩, .inl (by decide)⟩

theorem rows_iff (rows : List (Int32 × Option Int32)) :
    Rows {} snapshot "x" "y" rows ↔ rows = expected := chunks.rows_iff

/-- Moving the first null of y before 5 preserves x, every count and
the ordered present values, but cannot satisfy the same footer binding. -/
theorem rejects_moved_null :
    let moved := xs.zip [none, some (5 : Int32), none, some 9]
    moved.map Prod.fst = xs ∧ (moved.length : Int) = metadata.numRows ∧
      (moved.length : Int) = group.numRows ∧
      group.columns.map (·.metadata.numValues) = [(moved.length : Int), (moved.length : Int)] ∧
      (moved.map Prod.snd).count none = ys.count none ∧ (moved.map Prod.snd).filterMap id = ys.filterMap id ∧
      ¬ Rows {} snapshot "x" "y" moved := by
  dsimp only
  rw [rows_iff]
  decide

end Silmaril.Formats.Parquet.FlatColumn.Expanded.MixedPair.Examples
