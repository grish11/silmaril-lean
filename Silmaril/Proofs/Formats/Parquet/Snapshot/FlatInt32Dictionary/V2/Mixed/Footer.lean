module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.ExampleBytes
import all Silmaril.Formats.Parquet.Footer.Metadata.Examples
import all Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Footer

/-! The first group's footer bytes are unchanged. The second group has
two PLAIN pages and omits ColumnMetaData field 11. -/

namespace Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.Fixture

open Silmaril.Formats Silmaril.Formats.Parquet ThriftCompact ThriftCompact.Wire Footer.Wire
open Snapshot.FlatInt32Dictionary Snapshot.FlatInt32Dictionary.V2.Mixed.Examples
open FlatColumn.Expanded.OrderedInt32.Examples (shortInt singlePath chunkSpans chunkWire)
open Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Fixture (rootSpans leafSpans schemaIndex)

private def reader : Traversal.Reader := ⟨Footer.fileBytes source 95 185, {}, .canonical⟩
private theorem slice : reader.source.toList = footer := by decide +kernel

private def columnSpans : List Traversal.Field :=
  [⟨1, .payload .i32, 63, 64⟩, ⟨2, .payload .list, 65, 68⟩, ⟨3, .payload .list, 69, 72⟩,
   ⟨4, .payload .i32, 73, 74⟩, ⟨5, .payload .i64, 75, 76⟩, ⟨6, .payload .i64, 77, 78⟩,
   ⟨7, .payload .i64, 79, 80⟩, ⟨9, .payload .i64, 81, 82⟩]

private def groupSpans : List Traversal.Field :=
  [⟨1, .payload .list, 58, 84⟩, ⟨2, .payload .i64, 85, 86⟩, ⟨3, .payload .i64, 87, 88⟩]
private def fileSpans : List Traversal.Field :=
  [⟨1, .payload .i32, 1, 2⟩, ⟨2, .payload .list, 3, 18⟩, ⟨3, .payload .i64, 19, 20⟩, ⟨4, .payload .list, 21, 89⟩]

private theorem codes : ItemsWire (IntWire reader .i32) [0, 6] [0, 3] := by
  refine .cons (bytes := [0]) ?_ (.cons (bytes := [6]) ?_ .nil)
  all_goals exact .int _ (VarintWire.single (by decide) (by decide)) (by decide) (by decide)

private theorem encodings (d : Nat) :
    FieldWire .canonical reader.limits (d + 1) 1 2 [25] [37, 0, 6] (.payload .list) := by
  refine .list (listHeader := [37]) (body := [0, 6]) (type := .i32) (xs := [.int .i32 0, .int .i32 3])
    (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
    (.short rfl rfl (by decide)) ?_ (by decide) (by simp [Value.fieldType, Value.Fits])
  exact ItemsWire.map (Value.int .i32) codes

private theorem columnIndex (d : Nat) :
    IndexedFieldsWire .canonical reader.limits (d + 1) 0 62 columnBytes columnSpans :=
  .field (shortInt 0 1 .i32 1 21 2 1 (by decide)) <|
  .field (encodings d) <| .field (singlePath d 120) <|
  .field (shortInt 3 4 .i32 0 21 0 1 (by decide)) <|
  .field (shortInt 4 5 .i64 2 22 4 1 (by decide)) <|
  .field (shortInt 5 6 .i64 50 22 100 1 (by decide)) <|
  .field (shortInt 6 7 .i64 50 22 100 1 (by decide)) <|
  .field (shortInt 7 9 .i64 45 38 90 2 (by decide)) .stop

private theorem chunksIndex (d : Nat) :
    IndexedStructsWire .canonical reader.limits (d + 3) 59 ([38, 0, 28] ++ columnBytes ++ [0])
      [chunkSpans 59 83] :=
  .cons (bytes := [38, 0, 28] ++ columnBytes ++ [0])
    (chunkWire 59 (columnIndex d) (by decide)) (by decide) .nil

private theorem groupsIndex (d : Nat) :
    IndexedStructsWire .canonical reader.limits (d + 5) 22 (V2.Examples.groupBytes false ++ groupBytes)
      [V2.Fixture.groupSpans 22, groupSpans] := by
  refine .cons (V2.Fixture.groupIndex d 22 false) (by decide) (.cons (bytes := groupBytes) ?_ (by decide) .nil)
  refine .cons (.structList (header := [25]) (listHeader := [28])
    (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
    (.short rfl rfl (by simp)) (chunksIndex d) (by simp [reader])) ?_
  exact .field (shortInt 1 2 .i64 50 22 100 1 (by decide)) (.field (shortInt 2 3 .i64 2 22 4 1 (by decide)) .stop)

private theorem fileIndex : IndexedFieldsWire .canonical reader.limits 31 0 0 footer fileSpans := by
  refine .field (shortInt 0 1 .i32 2 21 4 1 (by decide)) ?_
  refine .cons (.structList (header := [25]) (listHeader := [44])
    (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
    (.short rfl rfl (by decide)) (schemaIndex 29) (by decide)) ?_
  refine .field (shortInt 2 3 .i64 3 22 6 1 (by decide)) ?_
  exact .cons (.structList (header := [25]) (listHeader := [44])
    (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
    (.short rfl rfl (by decide)) (groupsIndex 25) (by decide)) .stop

private theorem atSpan {α : Type} {spans : List Traversal.Field} {id : Int} {type : ValueType}
    {wire : List UInt8 → α → Prop} {value : α} (s : Nat) (bytes : List UInt8)
    (pos : spans.filter (·.id == id) = [⟨id, .payload type, s, s + bytes.length⟩])
    (data : footer.drop s = bytes ++ footer.drop (s + bytes.length))
    (body : wire bytes value) : FieldAt reader spans id type wire value :=
  ⟨s, bytes, _, pos, by rw [slice]; exact data, body⟩

private theorem text {s : String} {c : UInt8} (eq : (Bytes.mk s.toUTF8).toList = [c]) :
    TextWire reader [1, c] s := by
  unfold TextWire
  exact V2.Fixture.text eq

private theorem rootFields : Int32SchemaFields reader rootSpans ⟨none, none, none, "s", some 1⟩ :=
  .root rfl rfl rfl (atSpan 5 [1, 115] rfl rfl (text (by decide +kernel)))
    (atSpan 8 [2] rfl rfl (.int _ (.last 2 (by decide)) (by decide) (by decide)))

private theorem leafFields : Int32SchemaFields reader leafSpans ⟨some .int32, none, some .required, "x", none⟩ :=
  .leaf false (atSpan 11 [2] rfl rfl (.int _ (.last 2 (by decide)) (by decide) (by decide))) rfl
    (atSpan 13 [0] rfl rfl (.int _ (.last 0 (by decide)) (by decide) (by decide)))
    (atSpan 15 [1, 120] rfl rfl (text (by decide +kernel))) rfl

private theorem path : ListWire reader .binary (TextWire reader) [24, 1, 120] ["x"] :=
  ⟨[24], [1, 120], rfl, .short rfl rfl (by decide), .cons (text (by decide +kernel)) .nil, by decide⟩

private theorem indexedColumn :
    Int32ColumnFields reader (V2.Fixture.columnSpans 27) (V2.Examples.chunk false).metadata := by
  have items : ItemsWire (IntWire reader .i32) [0, 6, 16] [0, 3, 8] := by
    unfold IntWire
    exact V2.Fixture.codes
  have tags : ListWire reader .i32 (IntWire reader .i32) [53, 0, 6, 16] [0, 3, 8] :=
    ⟨[53], [0, 6, 16], rfl, .short rfl rfl (by decide), items, by decide⟩
  refine ⟨rfl, atSpan 28 [2] rfl rfl ?_, atSpan 30 [53, 0, 6, 16] rfl rfl tags,
    atSpan 35 [24, 1, 120] rfl rfl path, atSpan 39 [0] rfl rfl ?_, atSpan 41 [2] rfl rfl ?_,
    atSpan 43 [82] rfl rfl ?_, atSpan 45 [82] rfl rfl ?_, atSpan 47 [42] rfl rfl ?_, rfl,
    atSpan 49 [8] rfl rfl ?_, rfl, rfl⟩
  all_goals exact .int _ (VarintWire.single (by decide) (by decide)) (by decide) (by decide)

private theorem plainColumn : Int32ColumnFields reader columnSpans chunk.metadata := by
  have tags : ListWire reader .i32 (IntWire reader .i32) [37, 0, 6] [0, 3] :=
    ⟨[37], [0, 6], rfl, .short rfl rfl (by decide), codes, by decide⟩
  refine ⟨rfl, atSpan 63 [2] rfl rfl ?_, atSpan 65 [37, 0, 6] rfl rfl tags,
    atSpan 69 [24, 1, 120] rfl rfl path, atSpan 73 [0] rfl rfl ?_, atSpan 75 [4] rfl rfl ?_,
    atSpan 77 [100] rfl rfl ?_, atSpan 79 [100] rfl rfl ?_, atSpan 81 [90] rfl rfl ?_, rfl, rfl, rfl, rfl⟩
  all_goals exact .int _ (VarintWire.single (by decide) (by decide)) (by decide) (by decide)

private theorem indexedGroup : Int32GroupFields reader (V2.Fixture.groupSpans 22) (V2.Examples.group false) := by
  have col : Int32ChunkFields reader (chunkSpans 24 51) (V2.Examples.chunk false) := by
    refine ⟨by simp [chunkSpans], .inl rfl, atSpan 25 [0] rfl rfl ?_, ?_, rfl, rfl, rfl, rfl⟩
    · exact .int _ (.last 0 (by decide)) (by decide) (by decide)
    · exact ⟨27, _, footer.drop 51, 31, _, rfl, by rw [slice]; rfl, rfl,
        V2.Fixture.columnIndex 30 27 false, by decide, indexedColumn⟩
  refine ⟨?_, atSpan 53 [82] rfl rfl ?_, atSpan 55 [2] rfl rfl ?_, rfl, rfl⟩
  · exact ⟨23, 52, rfl, [28], _, footer.drop 52, _, .short rfl rfl (by simp),
      by simp [reader], V2.Fixture.chunksIndex 29 22 false, .cons col .nil, by rw [slice]; rfl, rfl⟩
  all_goals exact .int _ (VarintWire.single (by decide) (by decide)) (by decide) (by decide)

private theorem plainGroup : Int32GroupFields reader groupSpans group := by
  have col : Int32ChunkFields reader (chunkSpans 59 83) chunk := by
    refine ⟨by simp [chunkSpans], .inl rfl, atSpan 60 [0] rfl rfl ?_, ?_, rfl, rfl, rfl, rfl⟩
    · exact .int _ (.last 0 (by decide)) (by decide) (by decide)
    · exact ⟨62, _, footer.drop 83, 31, _, rfl, by rw [slice]; rfl, rfl,
        columnIndex 30, by decide, plainColumn⟩
  refine ⟨?_, atSpan 85 [100] rfl rfl ?_, atSpan 87 [4] rfl rfl ?_, rfl, rfl⟩
  · exact ⟨58, 84, rfl, [28], _, footer.drop 84, _, .short rfl rfl (by simp),
      by simp [reader], chunksIndex 29, .cons col .nil, by rw [slice]; rfl, rfl⟩
  all_goals exact .int _ (VarintWire.single (by decide) (by decide)) (by decide) (by decide)

public theorem fileWire : Int32MetadataWire
    ⟨Footer.fileBytes source 95 185, {}, .canonical⟩ 0 90 metadata := by
  change Int32MetadataWire reader 0 90 metadata
  refine ⟨31, footer, [], fileSpans, rfl, fileIndex, by decide, by simp [slice], rfl, ?_⟩
  refine ⟨by simp [fileSpans], atSpan 1 [4] rfl rfl ?_, ?_, atSpan 19 [6] rfl rfl ?_, ?_, rfl⟩
  · exact .int _ (.last 4 (by decide)) (by decide) (by decide)
  · exact ⟨3, 18, rfl, [44], _, footer.drop 18, _, .short rfl rfl (by decide), by decide, schemaIndex 31,
      .cons rootFields (.cons leafFields .nil), by rw [slice]; rfl, rfl⟩
  · exact .int _ (.last 6 (by decide)) (by decide) (by decide)
  · exact ⟨21, 89, rfl, [44], _, [0], _, .short rfl rfl (by decide), by decide, groupsIndex 27,
      .cons indexedGroup (.cons plainGroup .nil), by rw [slice]; rfl, rfl⟩

end Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.Fixture
