module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Fallback.ExampleBytes
import all Silmaril.Formats.Parquet.Footer.Metadata.Examples
import all Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Footer

/-! The strict 64-byte footer uses two-octet varints for the chunk and
group sizes. All structural indices are relative to the footer slice. -/

namespace Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Fallback.Fixture

open Silmaril.Formats Silmaril.Formats.Parquet ThriftCompact ThriftCompact.Wire Footer.Wire
open Snapshot.FlatInt32Dictionary.V2.Fallback.Examples
open FlatColumn.Expanded.OrderedInt32.Examples (shortInt singlePath chunkSpans chunkWire)
open Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Fixture
  (encodings rootSpans leafSpans)

private def reader : Traversal.Reader := ⟨Footer.fileBytes source 93 157, {}, .canonical⟩
private theorem slice : reader.source.toList = footer := by decide +kernel

private def columnSpans : List Traversal.Field :=
  [⟨1, .payload .i32, 28, 29⟩, ⟨2, .payload .list, 30, 34⟩, ⟨3, .payload .list, 35, 38⟩,
   ⟨4, .payload .i32, 39, 40⟩, ⟨5, .payload .i64, 41, 42⟩, ⟨6, .payload .i64, 43, 45⟩,
   ⟨7, .payload .i64, 46, 48⟩, ⟨9, .payload .i64, 49, 50⟩, ⟨11, .payload .i64, 51, 52⟩]

private def groupSpans : List Traversal.Field :=
  [⟨1, .payload .list, 23, 54⟩, ⟨2, .payload .i64, 55, 57⟩, ⟨3, .payload .i64, 58, 59⟩,
   ⟨6, .payload .i64, 60, 62⟩]

private def fileSpans : List Traversal.Field :=
  [⟨1, .payload .i32, 1, 2⟩, ⟨2, .payload .list, 3, 18⟩, ⟨3, .payload .i64, 19, 20⟩, ⟨4, .payload .list, 21, 63⟩]

private theorem schemaIndex (d : Nat) :
    IndexedStructsWire .canonical reader.limits (d + 1) 4 ((footer.drop 4).take 14) [rootSpans, leafSpans] := by
  refine .cons (bytes := [72, 1, 115, 21, 2, 0]) ?_ (by decide)
    (.cons (bytes := [21, 2, 37, 2, 24, 1, 120, 0]) ?_ (by decide) .nil)
  · refine .field (.value (v := .binary [115]) (header := [72]) (payload := [1, 115])
      (FieldHeaderWire.single (delta := 4) rfl (by decide) (by decide) rfl (by decide))
      (.binary (lengthBytes := [1]) (.last 1 (by decide)) (by decide) (by decide))
      (by simp [Value.Fits, reader])) ?_
    exact .field (shortInt 4 5 .i32 1 21 2 1 (by decide)) .stop
  · refine .field (shortInt 0 1 .i32 1 21 2 1 (by decide)) (.field (shortInt 1 3 .i32 1 37 2 2 (by decide)) ?_)
    exact .field (.value (v := .binary [120]) (header := [24]) (payload := [1, 120])
      (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
      (.binary (lengthBytes := [1]) (.last 1 (by decide)) (by decide) (by decide))
      (by change 1 ≤ reader.limits.maxBinaryBytes; decide)) .stop

private theorem sizeWire : IntWire reader .i64 [178, 1] 89 :=
  .int _ (.more 178 (by decide) (.last 1 (by decide)) (by decide)) (by decide) (by decide)

private theorem sizeField {d : Nat} (prev id : Int) (h : UInt8) (delta : Nat)
    (ok : h.toNat = 16 * delta + 6 ∧ 0 < delta ∧ id = prev + delta ∧ -32768 ≤ id ∧ id < 32768) :
    FieldWire .canonical reader.limits d prev id [h] [178, 1] (.payload .i64) :=
  .value (v := .int .i64 89) (FieldHeaderWire.single ok.1 ok.2.1 (by decide) ok.2.2.1 ok.2.2.2)
    sizeWire (by simp [Value.Fits])

private theorem columnIndex (d : Nat) :
    IndexedFieldsWire .canonical reader.limits (d + 1) 0 27 columnBytes columnSpans :=
  .field (shortInt 0 1 .i32 1 21 2 1 (by decide)) <|
  .field (encodings d) <| .field (singlePath d 120) <|
  .field (shortInt 3 4 .i32 0 21 0 1 (by decide)) <|
  .field (shortInt 4 5 .i64 8 22 16 1 (by decide)) <|
  .field (sizeField 5 6 22 1 (by decide)) <|
  .field (sizeField 6 7 22 1 (by decide)) <|
  .field (shortInt 7 9 .i64 26 38 52 2 (by decide)) <|
  .field (shortInt 9 11 .i64 4 38 8 2 (by decide)) .stop

private theorem chunksIndex (d : Nat) :
    IndexedStructsWire .canonical reader.limits (d + 3) 24 ([38, 0, 28] ++ columnBytes ++ [0])
      [chunkSpans 24 53] :=
  .cons (bytes := [38, 0, 28] ++ columnBytes ++ [0])
    (chunkWire 24 (columnIndex d) (by decide)) (by decide) .nil

private theorem groupsIndex (d : Nat) :
    IndexedStructsWire .canonical reader.limits (d + 5) 22 groupBytes [groupSpans] := by
  refine .cons (bytes := groupBytes) ?_ (by decide) .nil
  refine .cons (.structList (header := [25]) (listHeader := [28])
    (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
    (.short rfl rfl (by simp)) (chunksIndex d) (by simp [reader])) ?_
  exact .field (sizeField 1 2 22 1 (by decide)) <|
    .field (shortInt 2 3 .i64 8 22 16 1 (by decide)) <| .field (sizeField 3 6 54 3 (by decide)) .stop

private theorem fileIndex : IndexedFieldsWire .canonical reader.limits 31 0 0 footer fileSpans := by
  refine .field (shortInt 0 1 .i32 2 21 4 1 (by decide)) ?_
  refine .cons (.structList (header := [25]) (listHeader := [44])
    (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
    (.short rfl rfl (by decide)) (schemaIndex 29) (by decide)) ?_
  refine .field (shortInt 2 3 .i64 8 22 16 1 (by decide)) ?_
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
  unfold TextWire
  exact V2.Fixture.text eq

private theorem codes : ItemsWire (IntWire reader .i32) [0, 6, 16] [0, 3, 8] := by
  unfold IntWire
  exact V2.Fixture.codes

private theorem rootFields : Int32SchemaFields reader rootSpans ⟨none, none, none, "s", some 1⟩ :=
  .root rfl rfl rfl (atSpan 5 [1, 115] rfl rfl (text (by decide +kernel)))
    (atSpan 8 [2] rfl rfl (.int _ (.last 2 (by decide)) (by decide) (by decide)))

private theorem leafFields : Int32SchemaFields reader leafSpans ⟨some .int32, none, some .optional, "x", none⟩ :=
  .leaf true (atSpan 11 [2] rfl rfl (.int _ (.last 2 (by decide)) (by decide) (by decide))) rfl
    (atSpan 13 [2] rfl rfl (.int _ (.last 2 (by decide)) (by decide) (by decide)))
    (atSpan 15 [1, 120] rfl rfl (text (by decide +kernel))) rfl

private theorem columnFields : Int32ColumnFields reader columnSpans chunk.metadata := by
  have codeList : ListWire reader .i32 (IntWire reader .i32) [53, 0, 6, 16] [0, 3, 8] :=
    ⟨[53], [0, 6, 16], rfl, .short rfl rfl (by decide), codes, by decide⟩
  have path : ListWire reader .binary (TextWire reader) [24, 1, 120] ["x"] :=
    ⟨[24], [1, 120], rfl, .short rfl rfl (by decide), .cons (text (by decide +kernel)) .nil, by decide⟩
  refine ⟨rfl, atSpan 28 [2] rfl rfl ?_, atSpan 30 [53, 0, 6, 16] rfl rfl codeList,
    atSpan 35 [24, 1, 120] rfl rfl path, atSpan 39 [0] rfl rfl ?_, atSpan 41 [16] rfl rfl ?_,
    atSpan 43 [178, 1] rfl rfl sizeWire, atSpan 46 [178, 1] rfl rfl sizeWire,
    atSpan 49 [52] rfl rfl ?_, rfl, atSpan 51 [8] rfl rfl ?_, rfl, rfl⟩
  all_goals exact .int _ (VarintWire.single (by decide) (by decide)) (by decide) (by decide)

private theorem chunkFields : Int32ChunkFields reader (chunkSpans 24 53) chunk := by
  refine ⟨by simp [chunkSpans], .inl rfl, atSpan 25 [0] rfl rfl ?_, ?_, rfl, rfl, rfl, rfl⟩
  · exact .int _ (.last 0 (by decide)) (by decide) (by decide)
  · exact ⟨27, columnBytes, footer.drop 53, 31, columnSpans, rfl,
      by rw [slice]; rfl, rfl, columnIndex 30, by decide, columnFields⟩

private theorem groupFields : Int32GroupFields reader groupSpans group := by
  refine ⟨?_, atSpan 55 [178, 1] rfl rfl sizeWire, atSpan 58 [16] rfl rfl ?_, rfl,
    atSpan 60 [178, 1] rfl rfl sizeWire⟩
  · exact ⟨23, 54, rfl, [28], _, footer.drop 54, _, .short rfl rfl (by simp),
      by simp [reader], chunksIndex 29, .cons chunkFields .nil, by rw [slice]; rfl, rfl⟩
  · exact .int _ (.last 16 (by decide)) (by decide) (by decide)

public theorem fileWire : Int32MetadataWire
    ⟨Footer.fileBytes source 93 157, {}, .canonical⟩ 0 64 metadata := by
  change Int32MetadataWire reader 0 64 metadata
  refine ⟨31, footer, [], fileSpans, rfl, fileIndex, by decide, by simp [slice], rfl, ?_⟩
  refine ⟨by simp [fileSpans], atSpan 1 [4] rfl rfl ?_, ?_, atSpan 19 [16] rfl rfl ?_, ?_, rfl⟩
  · exact .int _ (.last 4 (by decide)) (by decide) (by decide)
  · exact ⟨3, 18, rfl, [44], _, footer.drop 18, _, .short rfl rfl (by decide), by decide, schemaIndex 31,
      .cons rootFields (.cons leafFields .nil), by rw [slice]; rfl, rfl⟩
  · exact .int _ (.last 16 (by decide)) (by decide) (by decide)
  · exact ⟨21, 63, rfl, [28], _, [0], _, .short rfl rfl (by decide), by decide, groupsIndex 27,
      .cons groupFields .nil, by rw [slice]; rfl, rfl⟩

end Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Fallback.Fixture
