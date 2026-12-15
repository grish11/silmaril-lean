module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.ExampleBytes
import all Silmaril.Formats.Parquet.Footer.Metadata.Examples
import all Silmaril.Formats.Parquet.FlatColumn.Defs

/-! Structural and typed Compact evidence at offsets relative to the footer. -/

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Fixture

open Silmaril.Formats Silmaril.Formats.Parquet ThriftCompact ThriftCompact.Wire Footer.Wire
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Examples
open FlatColumn.Expanded.OrderedInt32.Examples (shortInt singlePath chunkSpans chunkWire)

private def reader : Traversal.Reader := ⟨Footer.fileBytes source 52 109, {}, .canonical⟩
private theorem slice : reader.source.toList = footer := by decide +kernel

private def rootSpans : List Traversal.Field := [⟨4, .payload .binary, 5, 7⟩, ⟨5, .payload .i32, 8, 9⟩]
private def leafSpans : List Traversal.Field :=
  [⟨1, .payload .i32, 11, 12⟩, ⟨3, .payload .i32, 13, 14⟩, ⟨4, .payload .binary, 15, 17⟩]

private def columnSpans : List Traversal.Field :=
  [⟨1, .payload .i32, 28, 29⟩, ⟨2, .payload .list, 30, 33⟩, ⟨3, .payload .list, 34, 37⟩,
   ⟨4, .payload .i32, 38, 39⟩, ⟨5, .payload .i64, 40, 41⟩, ⟨6, .payload .i64, 42, 43⟩,
   ⟨7, .payload .i64, 44, 45⟩, ⟨9, .payload .i64, 46, 47⟩]

private def groupSpans : List Traversal.Field :=
  [⟨1, .payload .list, 23, 49⟩, ⟨2, .payload .i64, 50, 51⟩, ⟨3, .payload .i64, 52, 53⟩,
   ⟨6, .payload .i64, 54, 55⟩]

private def fileSpans : List Traversal.Field :=
  [⟨1, .payload .i32, 1, 2⟩, ⟨2, .payload .list, 3, 18⟩, ⟨3, .payload .i64, 19, 20⟩, ⟨4, .payload .list, 21, 56⟩]

private theorem schemaIndex (d : Nat) :
    IndexedStructsWire .canonical reader.limits (d + 1) 4 ((footer.drop 4).take 14) [rootSpans, leafSpans] := by
  refine .cons (bytes := [72, 1, 115, 21, 2, 0]) ?_ (by decide)
    (.cons (bytes := [21, 4, 37, 2, 24, 1, 110, 0]) ?_ (by decide) .nil)
  · refine .field (.value (v := .binary [115]) (header := [72]) (payload := [1, 115])
      (FieldHeaderWire.single (delta := 4) rfl (by decide) (by decide) rfl (by decide))
      (.binary (lengthBytes := [1]) (.last 1 (by decide)) (by decide) (by decide))
      (by simp [Value.Fits, reader])) ?_
    exact .field (shortInt 4 5 .i32 1 21 2 1 (by decide)) .stop
  · refine .field (shortInt 0 1 .i32 2 21 4 1 (by decide)) (.field (shortInt 1 3 .i32 1 37 2 2 (by decide)) ?_)
    exact .field (.value (v := .binary [110]) (header := [24]) (payload := [1, 110])
      (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
      (.binary (lengthBytes := [1]) (.last 1 (by decide)) (by decide) (by decide))
      (by change 1 ≤ reader.limits.maxBinaryBytes; decide)) .stop

private theorem codes : ItemsWire (IntWire reader .i32) [6, 10] [3, 5] := by
  refine .cons (bytes := [6]) ?_ (.cons (bytes := [10]) ?_ .nil)
  all_goals exact .int _ (VarintWire.single (by decide) (by decide)) (by decide) (by decide)

private theorem encodings (d : Nat) :
    FieldWire .canonical reader.limits (d + 1) 1 2 [25] [37, 6, 10] (.payload .list) := by
  refine .list (listHeader := [37]) (body := [6, 10]) (type := .i32) (xs := [.int .i32 3, .int .i32 5])
    (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
    (.short rfl rfl (by decide)) ?_ (by decide) (by simp [Value.fieldType, Value.Fits])
  exact ItemsWire.map (Value.int .i32) codes

private theorem columnIndex (d : Nat) :
    IndexedFieldsWire .canonical reader.limits (d + 1) 0 27 columnBytes columnSpans :=
  .field (shortInt 0 1 .i32 2 21 4 1 (by decide)) <|
  .field (encodings d) <| .field (singlePath d 110) <|
  .field (shortInt 3 4 .i32 0 21 0 1 (by decide)) <|
  .field (shortInt 4 5 .i64 6 22 12 1 (by decide)) <|
  .field (shortInt 5 6 .i64 48 22 96 1 (by decide)) <|
  .field (shortInt 6 7 .i64 48 22 96 1 (by decide)) <|
  .field (shortInt 7 9 .i64 4 38 8 2 (by decide)) .stop

private theorem chunksIndex (d : Nat) :
    IndexedStructsWire .canonical reader.limits (d + 3) 24 ([38, 0, 28] ++ columnBytes ++ [0])
      [chunkSpans 24 48] :=
  .cons (bytes := [38, 0, 28] ++ columnBytes ++ [0])
    (chunkWire 24 (columnIndex d) (by decide)) (by decide) .nil

private theorem groupsIndex (d : Nat) :
    IndexedStructsWire .canonical reader.limits (d + 5) 22 groupBytes [groupSpans] := by
  refine .cons (bytes := groupBytes) ?_ (by decide) .nil
  refine .cons (.structList (header := [25]) (listHeader := [28])
    (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
    (.short rfl rfl (by simp)) (chunksIndex d) (by simp [reader])) ?_
  exact .field (shortInt 1 2 .i64 48 22 96 1 (by decide)) <|
    .field (shortInt 2 3 .i64 6 22 12 1 (by decide)) <| .field (shortInt 3 6 .i64 48 54 96 3 (by decide)) .stop

private theorem fileIndex : IndexedFieldsWire .canonical reader.limits 31 0 0 footer fileSpans := by
  refine .field (shortInt 0 1 .i32 2 21 4 1 (by decide)) ?_
  refine .cons (.structList (header := [25]) (listHeader := [44])
    (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
    (.short rfl rfl (by decide)) (schemaIndex 29) (by decide)) ?_
  refine .field (shortInt 2 3 .i64 6 22 12 1 (by decide)) ?_
  exact .cons (.structList (header := [25]) (listHeader := [28])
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
  simp only [TextWire, eq]
  exact ⟨.binary (lengthBytes := [1]) (.last 1 (by decide)) (by decide) (by simp), by simp [reader]⟩

private theorem rootFields : FlatSchemaFields (fun _ => .int64) reader rootSpans ⟨none, none, none, "s", some 1⟩ :=
  .root rfl rfl rfl (atSpan 5 [1, 115] rfl rfl (text (by decide +kernel)))
    (atSpan 8 [2] rfl rfl (.int _ (.last 2 (by decide)) (by decide) (by decide)))

private theorem leafFields : FlatSchemaFields (fun _ => .int64) reader leafSpans ⟨some .int64, none, some .optional, "n", none⟩ :=
  .leaf true (atSpan 11 [4] rfl rfl (.int _ (.last 4 (by decide)) (by decide) (by decide))) rfl
    (atSpan 13 [2] rfl rfl (.int _ (.last 2 (by decide)) (by decide) (by decide)))
    (atSpan 15 [1, 110] rfl rfl (text (by decide +kernel))) rfl

private theorem sizeWire : IntWire reader .i64 [96] 48 :=
  .int _ (.last 96 (by decide)) (by decide) (by decide)

private theorem columnFields : FlatColumnFields (fun _ => .int64) reader columnSpans chunk.metadata := by
  have codeList : ListWire reader .i32 (IntWire reader .i32) [37, 6, 10] [3, 5] :=
    ⟨[37], [6, 10], rfl, .short rfl rfl (by decide), codes, by decide⟩
  have path : ListWire reader .binary (TextWire reader) [24, 1, 110] ["n"] :=
    ⟨[24], [1, 110], rfl, .short rfl rfl (by decide), .cons (text (by decide +kernel)) .nil, by decide⟩
  refine ⟨rfl, atSpan 28 [4] rfl rfl ?_, atSpan 30 [37, 6, 10] rfl rfl codeList,
    atSpan 34 [24, 1, 110] rfl rfl path, atSpan 38 [0] rfl rfl ?_, atSpan 40 [12] rfl rfl ?_,
    atSpan 42 [96] rfl rfl sizeWire, atSpan 44 [96] rfl rfl sizeWire,
    atSpan 46 [8] rfl rfl ?_, rfl, rfl, rfl, rfl⟩
  all_goals exact .int _ (VarintWire.single (by decide) (by decide)) (by decide) (by decide)

private theorem chunkFields : FlatChunkFields (fun _ => .int64) reader (chunkSpans 24 48) chunk := by
  refine ⟨by simp [chunkSpans], .inl rfl, atSpan 25 [0] rfl rfl ?_, ?_, rfl, rfl, rfl, rfl⟩
  · exact .int _ (.last 0 (by decide)) (by decide) (by decide)
  · exact ⟨27, columnBytes, footer.drop 48, 31, columnSpans, rfl,
      by rw [slice]; rfl, rfl, columnIndex 30, by decide, columnFields⟩

private theorem groupFields : FlatGroupFields (fun _ => .int64) reader groupSpans rg := by
  refine ⟨?_, atSpan 50 [96] rfl rfl sizeWire, atSpan 52 [12] rfl rfl ?_, rfl,
    atSpan 54 [96] rfl rfl sizeWire⟩
  · exact ⟨23, 49, rfl, [28], _, footer.drop 49, _, .short rfl rfl (by simp),
      by simp [reader], chunksIndex 29, .cons chunkFields .nil, by rw [slice]; rfl, rfl⟩
  · exact .int _ (.last 12 (by decide)) (by decide) (by decide)

public theorem fileWire : FlatMetadataWire (fun _ => .int64)
    ⟨Footer.fileBytes source 52 109, {}, .canonical⟩ 0 57 metadata := by
  change FlatMetadataWire (fun _ => .int64) reader 0 57 metadata
  refine ⟨31, footer, [], fileSpans, rfl, fileIndex, by decide, by simp [slice], rfl, ?_⟩
  refine ⟨by simp [fileSpans], atSpan 1 [4] rfl rfl ?_, ?_, atSpan 19 [12] rfl rfl ?_, ?_, rfl⟩
  · exact .int _ (.last 4 (by decide)) (by decide) (by decide)
  · exact ⟨3, 18, rfl, [44], _, footer.drop 18, _, .short rfl rfl (by decide), by decide, schemaIndex 31,
      .cons rootFields (.cons leafFields .nil), by rw [slice]; rfl, rfl⟩
  · exact .int _ (.last 12 (by decide)) (by decide) (by decide)
  · exact ⟨21, 56, rfl, [28], _, [0], _, .short rfl rfl (by decide), by decide, groupsIndex 27,
      .cons groupFields .nil, by rw [slice]; rfl, rfl⟩

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Fixture
