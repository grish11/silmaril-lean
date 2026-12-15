module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Gzip.Ordered.Thms
public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Gzip.Pair.Examples
public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Examples
import Silmaril.Formats.Parquet.Footer.Validation.Thms
import Silmaril.Formats.Parquet.Footer.Validation.ListNames.Thms
import Silmaril.Formats.Parquet.FlatInt32Writer.Defs
import all Batteries.Data.Except
import all Silmaril.Formats.Parquet.FlatColumn.Defs
import all Silmaril.Formats.Parquet.Snapshot.Defs
import all Silmaril.Formats.Parquet.Footer.Metadata.Defs
import all Silmaril.Formats.Parquet.Footer.Validation.Defs
import all Silmaril.Formats.ThriftCompact.Traversal.Defs

/-! A separate three-leaf regression. Keep the two-column data prefix
and append the pinned file's third raw page under a new name. -/

public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk.ThreeColumnExamples

open Page.HeaderWire
open PageBody (table)
open TwoColumnExamples (xs ys xColumn yColumn yLeaf)

/-- Three required INT32 leaves. All three chunks declare GZIP. -/
@[expose] def footerBytes : List UInt8 :=
  [21, 4, 25, 76, 72, 6, 115, 99, 104, 101, 109, 97, 21, 6, 0,
   21, 2, 37, 0, 24, 1, 120, 0, 21, 2, 37, 0, 24, 1, 121, 0, 21, 2, 37, 0, 24, 1, 122, 0,
   22, 4, 25, 28, 25, 60,
   38, 0, 28, 21, 2, 25, 37, 0, 6, 25, 24, 1, 120, 21, 4, 22, 4, 22, 60, 22, 96, 38, 8, 0, 0,
   38, 0, 28, 21, 2, 25, 37, 0, 6, 25, 24, 1, 121, 21, 4, 22, 4, 22, 64, 22, 64, 38, 104, 0, 0,
   38, 0, 28, 21, 2, 25, 37, 0, 6, 25, 24, 1, 122, 21, 4, 22, 4, 22, 64, 22, 64, 38, 168, 1, 0, 0,
   22, 188, 1, 22, 4, 0, 0]

@[expose] def source : Silmaril.Formats.Bytes := .ofList <|
  TwoColumnExamples.source.toList.take 84 ++ sourceSlice ChunkExamples.source 68 100 ++
    footerBytes ++ [128, 0, 0, 0, 0x50, 0x41, 0x52, 0x31]

private theorem xChunk : ChunkBytes table 2 {} source ⟨4, 52⟩ 2 (xs.map some) :=
  TwoColumnExamples.xChunk.of_prefix_eq (by decide +kernel)

private theorem yChunk : ChunkBytes table 2 {} source ⟨52, 84⟩ 2 (ys.map some) :=
  TwoColumnExamples.yChunk.of_prefix_eq (by decide +kernel)

private def third : Page.Frame := ⟨Page.HeaderWire.Examples.header, ⟨84, 108⟩, ⟨108, 116⟩⟩

private theorem zChunk : ChunkBytes table 2 {} source ⟨84, 116⟩ 2 [some 3, some (-3)] := by
  refine ⟨[third], [[some 3, some (-3)]], ?_, .cons ?_ .nil, rfl, by decide⟩
  · have hdr : sourceSlice source 84 108 = Page.HeaderWire.Examples.headerBytes := by decide +kernel
    exact ⟨by decide, by decide +kernel, by decide,
      .cons ⟨⟨by decide, rfl, by decide, rfl, rfl, by decide⟩,
        hdr ▸ Page.HeaderWire.Examples.header_wire, by decide⟩ (.nil 116)⟩
  · have body : (frameBody source third).toList =
        (frameBody ChunkExamples.source RequiredChunkBytesExamples.frame3).toList := by decide +kernel
    unfold FramePage
    rw [body]
    have rest := (List.forall₂_cons.mp RequiredChunkBytesExamples.pages).2
    exact (List.forall₂_cons.mp (List.forall₂_cons.mp rest).2).1

@[expose] def zColumn : Footer.ColumnChunk :=
  { yColumn with metadata := { yColumn.metadata with pathInSchema := ["z"], dataPageOffset := 84 } }

@[expose] def zLeaf : Footer.SchemaElement := { yLeaf with name := "z" }
@[expose] def group : Footer.RowGroup := ⟨[xColumn, yColumn, zColumn], 94, 2, none, none⟩

@[expose] def metadata : Footer.Metadata :=
  ⟨2, [⟨none, none, none, "schema", some 3⟩, MixedGzipExamples.leaf, yLeaf, zLeaf], 2, [group], none⟩

theorem footer : Footer.readFooter {} source = .ok (⟨116, 244⟩, metadata) := by
  decide +kernel

private theorem valid : Footer.validate 116 32 metadata = .ok () := by
  unfold Footer.validate Footer.schemaLeaves
  rw [Footer.ListNames.schemaLeavesWith_eq]
  decide +kernel

def snapshot : Snapshot.Checked := ⟨source, ⟨116, 244⟩, metadata, #[group], false, false⟩

theorem checked : Snapshot.check (Failure := Unit) {} source = .ok snapshot := by
  rw [Snapshot.check, footer]
  simp only [Except.mapError, bind, Except.bind, valid]
  rfl

@[expose] def names : List String := ["x", "y", "z"]

private def binding : (i : Fin 3) → Binding snapshot ⟨names[i.val]'i.isLt, .int32, .required⟩
  | ⟨0, _⟩ => ⟨0, MixedGzipExamples.leaf, rfl, rfl, rfl, rfl⟩
  | ⟨1, _⟩ => ⟨1, yLeaf, rfl, rfl, rfl, rfl⟩
  | ⟨2, _⟩ => ⟨2, zLeaf, rfl, rfl, rfl, rfl⟩

def leaves : RequiredLeaves snapshot names where
  nonempty := by decide
  distinct := by decide
  schema := ⟨_, _, rfl, rfl, rfl⟩
  binding := binding
  ordinal := by decide

theorem bound (i : Fin names.length) :
    bindColumn snapshot ⟨names[i.val], .int32, .required⟩ = .ok (leaves.binding i) := by
  rcases i with ⟨_ | _ | _ | k, h⟩ <;> try rfl
  change k + 3 < 3 at h
  omega

@[expose] def row (a b c : Int32) (i : Fin names.length) : Int32 :=
  if i.val = 0 then a else if i.val = 1 then b else c

@[expose] def expected : List (Fin names.length → Int32) := [row 1 2 3, row (-1) (-2) (-3)]

private def spans (i : Fin names.length) : Footer.Span :=
  if i.val = 0 then ⟨4, 52⟩ else if i.val = 1 then ⟨52, 84⟩ else ⟨84, 116⟩

theorem chunks : GzipChunks {} leaves group (fun i => expected.map (· i)) := by
  refine ⟨rfl, spans, by decide, ?_⟩
  intro i
  rcases i with ⟨_ | _ | _ | k, h⟩
  · exact ⟨xColumn, rfl, rfl, xChunk, rfl, rfl, by decide, rfl, rfl, rfl, rfl⟩
  · exact ⟨yColumn, rfl, rfl, yChunk, rfl, rfl, by decide, rfl, rfl, rfl, rfl⟩
  · exact ⟨zColumn, rfl, rfl, zChunk, rfl, rfl, by decide, rfl, rfl, rfl, rfl⟩
  · change k + 3 < 3 at h
    omega

theorem selected : GzipOrdered {} leaves [expected] expected where
  declared := Footer.validate_signed_rowCounts valid
  groups := .cons (GzipOrderedGroup.iff_projections.mpr chunks) .nil
  ordered := rfl

theorem rows_iff (rows : List (Fin names.length → Int32)) :
    (∃ b : RequiredLeaves snapshot names, ∃ parts, GzipOrdered {} b parts rows) ↔ rows = expected := by
  refine ⟨fun ⟨_, _, h⟩ => (h.unique selected).2, ?_⟩
  rintro rfl
  exact ⟨leaves, _, selected⟩

@[expose] def exchanged : List (Fin names.length → Int32) := [row 1 3 2, row (-1) (-3) (-2)]

/-- Exchanging y and z under fixed names preserves the counts. -/
theorem rejects_exchanged :
    (exchanged.length : Int) = group.numRows ∧ (exchanged.length : Int) = metadata.numRows ∧
    ¬ ∃ b : RequiredLeaves snapshot names, ∃ parts, GzipOrdered {} b parts exchanged := by
  rw [rows_iff]
  refine ⟨by decide, by decide, ?_⟩
  intro same
  exact (by decide : [3, -3] ≠ ([2, -2] : List Int32))
    (congrArg (List.map (fun r : Fin names.length → Int32 => r ⟨1, by decide⟩)) same)

end Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk.ThreeColumnExamples
