module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Gzip.Thms
public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Collection.Examples
public import Silmaril.Formats.Parquet.Page.Header.Wire.Examples
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Examples
import Silmaril.Formats.Parquet.FlatInt32Writer.Defs
import Silmaril.Formats.Parquet.Footer.Validation.ListNames.Thms
import all Batteries.Data.Except
import all Silmaril.Formats.Parquet.FlatColumn.Defs
import all Silmaril.Formats.Parquet.Snapshot.Defs
import all Silmaril.Formats.Parquet.Footer.Metadata.Defs
import all Silmaril.Formats.Parquet.Footer.Validation.Defs
import all Silmaril.Formats.ThriftCompact.Traversal.Defs

/-! A synthetic 153-byte file with one GZIP column and two required V2 PLAIN
pages. The first uses the fixed-Huffman body from `Expanded.Collection.Examples`.
The second reuses the raw header and values of page two of the pinned file.
The new Compact footer selects both pages in a single chunk. -/

public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk.MixedGzipExamples

open Page.HeaderWire
open PageBody (table)
open ThriftCompact.Wire

/-- A 22-byte V2 header with 26 stored bytes, 8 expanded bytes and an explicit true flag. -/
@[expose] def gzipHeaderBytes : List UInt8 :=
  [0x15, 0x06, 0x15, 0x10, 0x15, 0x34, 0x5c, 0x15, 0x04, 0x15, 0x00,
   0x15, 0x04, 0x15, 0x00, 0x15, 0x00, 0x15, 0x00, 0x11, 0x00, 0x00]

@[expose] def gzipHeader : Page.Header := ⟨8, 26, none, .dataV2 ⟨2, 0, 2, 0, 0, 0, true⟩⟩

private def fields : List (Int × Value) :=
  [(1, .int .i32 3), (2, .int .i32 8), (3, .int .i32 26),
   (8, .struct [(1, .int .i32 2), (2, .int .i32 0), (3, .int .i32 2), (4, .int .i32 0),
     (5, .int .i32 0), (6, .int .i32 0), (7, .bool true)])]

private theorem gzipHeader_wire : HeaderV2Wire {} gzipHeaderBytes gzipHeader := by
  refine ⟨fields, ?_, ?_, ?_⟩
  · exact FieldsWire.i32 0x15 0x06 1 (by decide) <|
      FieldsWire.i32 0x15 0x10 1 (by decide) <|
      FieldsWire.i32 0x15 0x34 1 (by decide) <|
      FieldsWire.struct (rest := [0x00]) 0x5c 5 (by decide)
        (FieldsWire.i32 0x15 0x04 1 (by decide) <|
         FieldsWire.i32 0x15 0x00 1 (by decide) <|
         FieldsWire.i32 0x15 0x04 1 (by decide) <|
         FieldsWire.i32 0x15 0x00 1 (by decide) <|
         FieldsWire.i32 0x15 0x00 1 (by decide) <|
         FieldsWire.i32 0x15 0x00 1 (by decide) <|
         FieldsWire.bool 0x11 1 true (by decide) (.stop 7)) (.stop 8)
  · simp [Fits, Value.Fits, FieldsFit, fields]
  · refine ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨_, _, rfl, rfl, ?_⟩⟩
    exact ⟨rfl, rfl, rfl, by decide, rfl, rfl, rfl, .inr rfl, by decide⟩

/-- Compact metadata for the single required leaf `x`. The stored and
uncompressed chunk sizes include both page headers. -/
@[expose] def footerBytes : List UInt8 :=
  [21, 4, 25, 44, 72, 6, 115, 99, 104, 101, 109, 97, 21, 2, 0,
   21, 2, 37, 0, 24, 1, 120, 0, 22, 8, 25, 28, 25, 28, 38, 0, 28,
   21, 2, 25, 37, 0, 6, 25, 24, 1, 120, 21, 4, 22, 8, 22, 124, 22, 160, 1, 38, 8,
   0, 0, 22, 124, 22, 8, 0, 0]

@[expose] def source : Silmaril.Formats.Bytes := .ofList <|
  [0x50, 0x41, 0x52, 0x31] ++ gzipHeaderBytes ++ Expanded.Examples.stored ++
  Page.HeaderWire.Examples.headerBytes ++ [2, 0, 0, 0, 254, 255, 255, 255] ++
  footerBytes ++ [61, 0, 0, 0, 0x50, 0x41, 0x52, 0x31]

@[expose] def first : Page.Frame := ⟨gzipHeader, ⟨4, 26⟩, ⟨26, 52⟩⟩
@[expose] def second : Page.Frame := ⟨Page.HeaderWire.Examples.header, ⟨52, 76⟩, ⟨76, 84⟩⟩

theorem frames : ChunkFrames {} source ⟨4, 84⟩ [first, second] := by
  have a : sourceSlice source 4 26 = gzipHeaderBytes := by decide +kernel
  have b : sourceSlice source 52 76 = Page.HeaderWire.Examples.headerBytes := by decide +kernel
  refine ⟨by decide, by decide +kernel, by decide, ?_⟩
  exact .cons ⟨⟨by decide, rfl, by decide, rfl, rfl, by decide⟩, a ▸ gzipHeader_wire, by decide⟩ <|
    .cons ⟨⟨by decide, rfl, by decide, rfl, rfl, by decide⟩,
      b ▸ Page.HeaderWire.Examples.header_wire, by decide⟩ (.nil 84)

@[expose] def expected : List (Option Int32) := [some 1, some (-1), some 2, some (-2)]

/-- Transport the existing page witnesses along equalities of their exact stored slices. -/
theorem pages : List.Forall₂ (FramePage table 2 source) [first, second]
    [[some 1, some (-1)], [some 2, some (-2)]] := by
  refine .cons ?_ (.cons ?_ .nil)
  · have body : (frameBody source first).toList = Expanded.Examples.stored := by decide +kernel
    refine ⟨⟨⟨26, 8⟩, Expanded.Examples.counts, true⟩, rfl, ?_⟩
    rw [body]
    exact Expanded.Examples.page
  · have body : (frameBody source second).toList =
        (frameBody ChunkExamples.source RequiredChunkBytesExamples.frame2).toList := by decide +kernel
    unfold FramePage
    rw [body]
    exact (List.forall₂_cons.mp (List.forall₂_cons.mp RequiredChunkBytesExamples.pages).2).1

theorem chunkBytes : ChunkBytes table 2 {} source ⟨4, 84⟩ 4 expected :=
  ⟨_, _, frames, pages, rfl, by decide⟩

@[expose] def leaf : Footer.SchemaElement := ⟨some .int32, none, some .required, "x", none⟩

@[expose] def column : Footer.ColumnChunk :=
  { fileOffset := 0
    metadata := {
      physicalType := .int32, encodings := [0, 3], pathInSchema := ["x"], codec := 2,
      numValues := 4, totalUncompressedSize := 62, totalCompressedSize := 80, dataPageOffset := 4,
      indexPageOffset := none, dictionaryPageOffset := none,
      bloomFilterOffset := none, bloomFilterLength := none }
    offsetIndexOffset := none, offsetIndexLength := none,
    columnIndexOffset := none, columnIndexLength := none }

@[expose] def group : Footer.RowGroup := ⟨[column], 62, 4, none, none⟩

@[expose] def metadata : Footer.Metadata :=
  ⟨2, [⟨none, none, none, "schema", some 1⟩, leaf], 4, [group], none⟩

theorem footer : Footer.readFooter {} source = .ok (⟨84, 145⟩, metadata) := by
  decide +kernel

private theorem valid : Footer.validate 84 32 metadata = .ok () := by
  unfold Footer.validate Footer.schemaLeaves
  rw [Footer.ListNames.schemaLeavesWith_eq]
  decide +kernel

def snapshot : Snapshot.Checked := ⟨source, ⟨84, 145⟩, metadata, #[group], false, false⟩

theorem checked : Snapshot.check (Failure := Unit) {} source = .ok snapshot := by
  rw [Snapshot.check, footer]
  simp only [Except.mapError, bind, Except.bind, valid]
  rfl

def binding : Binding snapshot ⟨"x", .int32, .required⟩ :=
  ⟨0, leaf, rfl, rfl, rfl, rfl⟩

theorem bound : bindColumn snapshot ⟨"x", .int32, .required⟩ = .ok binding := by
  rfl

theorem selected : SelectedChunk table {} binding group column ⟨4, 84⟩ expected where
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
  bytes := chunkBytes

/-- The only observation for the mixed column, in serialized page order. -/
theorem selected_iff (slots : List (Option Int32)) :
    (∃ g c span, SelectedChunk table {} binding g c span slots) ↔ slots = expected := by
  constructor
  · rintro ⟨_, _, _, h⟩
    exact (selected.unique_gzip h rfl).symm
  · rintro rfl
    exact ⟨group, column, ⟨4, 84⟩, selected⟩

/-- Exchanging the two pages' values preserves the count but violates the binding. -/
theorem rejects_reordered :
    (expected.drop 2 ++ expected.take 2).length = expected.length ∧
      ¬ ∃ g c span, SelectedChunk table {} binding g c span (expected.drop 2 ++ expected.take 2) := by
  rw [selected_iff]
  decide

end Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk.MixedGzipExamples
