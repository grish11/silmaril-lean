module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.ExampleBytes
import all Silmaril.Formats.Parquet.Footer.Metadata.Examples
import all Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Footer
import all Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Fallback.Footer
import all Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.Footer

/-! Bind both groups to the same strict Compact slice. The second column
has no dictionary offset and the second group omits its stored total. -/

namespace Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.Fixture

open Silmaril.Formats Silmaril.Formats.Parquet ThriftCompact ThriftCompact.Wire Footer.Wire
open Snapshot.FlatInt32Dictionary.V2.Codec.Examples
open FlatColumn.Expanded.OrderedInt32.Examples (shortInt singlePath chunkSpans chunkWire)
open Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Fixture
  (encodings rootSpans leafSpans)

private def reader : Traversal.Reader := ⟨Footer.fileBytes source 133 230, {}, .canonical⟩
private theorem slice : reader.source.toList = footer := by decide +kernel

open Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Fallback.Fixture
  (columnSpans groupSpans schemaIndex sizeField)

private theorem text {s : String} {c : UInt8} (eq : (Bytes.mk s.toUTF8).toList = [c]) :
    TextWire reader [1, c] s := by
  unfold TextWire
  exact V2.Fixture.text eq

private theorem codes : ItemsWire (IntWire reader .i32) [0, 6, 16] [0, 3, 8] := by
  unfold IntWire
  exact V2.Fixture.codes

private theorem sizeWire : IntWire reader .i64 [178, 1] 89 :=
  .int _ (.more 178 (by decide) (.last 1 (by decide)) (by decide)) (by decide) (by decide)

private theorem storedWire : IntWire reader .i64 [182, 1] 91 :=
  .int _ (.more 182 (by decide) (.last 1 (by decide)) (by decide)) (by decide) (by decide)

private theorem storedField {d : Nat} (prev id : Int) (h : UInt8) (delta : Nat)
    (ok : h.toNat = 16 * delta + 6 ∧ 0 < delta ∧ id = prev + delta ∧ -32768 ≤ id ∧ id < 32768) :
    FieldWire .canonical reader.limits d prev id [h] [182, 1] (.payload .i64) :=
  .value (v := .int .i64 91) (FieldHeaderWire.single ok.1 ok.2.1 (by decide) ok.2.2.1 ok.2.2.2)
    storedWire (by simp [Value.Fits])

private theorem columnIndex (d : Nat) :
    IndexedFieldsWire .canonical reader.limits (d + 1) 0 27 firstColumn columnSpans :=
  .field (shortInt 0 1 .i32 1 21 2 1 (by decide)) <|
  .field (encodings d) <| .field (singlePath d 120) <|
  .field (shortInt 3 4 .i32 1 21 2 1 (by decide)) <|
  .field (shortInt 4 5 .i64 8 22 16 1 (by decide)) <|
  .field (sizeField 5 6 22 1 (by decide)) <|
  .field (storedField 6 7 22 1 (by decide)) <|
  .field (shortInt 7 9 .i64 28 38 56 2 (by decide)) <|
  .field (shortInt 9 11 .i64 4 38 8 2 (by decide)) .stop

private theorem chunksIndex (d : Nat) :
    IndexedStructsWire .canonical reader.limits (d + 3) 24 ([38, 0, 28] ++ firstColumn ++ [0])
      [chunkSpans 24 53] :=
  .cons (bytes := [38, 0, 28] ++ firstColumn ++ [0])
    (chunkWire 24 (columnIndex d) (by decide)) (by decide) .nil

private def plainSpans : List Traversal.Field :=
  [⟨1, .payload .i32, 69, 70⟩, ⟨2, .payload .list, 71, 74⟩, ⟨3, .payload .list, 75, 78⟩,
   ⟨4, .payload .i32, 79, 80⟩, ⟨5, .payload .i64, 81, 82⟩, ⟨6, .payload .i64, 83, 84⟩,
   ⟨7, .payload .i64, 85, 86⟩, ⟨9, .payload .i64, 87, 89⟩]

private def secondSpans : List Traversal.Field :=
  [⟨1, .payload .list, 64, 91⟩, ⟨2, .payload .i64, 92, 93⟩, ⟨3, .payload .i64, 94, 95⟩]

private def fileSpans : List Traversal.Field :=
  [⟨1, .payload .i32, 1, 2⟩, ⟨2, .payload .list, 3, 18⟩, ⟨3, .payload .i64, 19, 20⟩, ⟨4, .payload .list, 21, 96⟩]

private theorem offsetWire : IntWire reader .i64 [190, 1] 95 :=
  .int _ (.more 190 (by decide) (.last 1 (by decide)) (by decide)) (by decide) (by decide)

private theorem plainIndex (d : Nat) :
    IndexedFieldsWire .canonical reader.limits (d + 1) 0 68 secondColumn plainSpans :=
  .field (shortInt 0 1 .i32 1 21 2 1 (by decide)) <|
  .field (Mixed.Fixture.encodings d) <| .field (singlePath d 120) <|
  .field (shortInt 3 4 .i32 0 21 0 1 (by decide)) <|
  .field (shortInt 4 5 .i64 4 22 8 1 (by decide)) <|
  .field (shortInt 5 6 .i64 38 22 76 1 (by decide)) <|
  .field (shortInt 6 7 .i64 38 22 76 1 (by decide)) <|
  .field (.value (v := .int .i64 95) (header := [38]) (payload := [190, 1])
    (FieldHeaderWire.single (delta := 2) rfl (by decide) (by decide) rfl (by decide))
    offsetWire (by simp [Value.Fits])) .stop

private theorem secondIndex (d : Nat) :
    IndexedStructsWire .canonical reader.limits (d + 3) 65 ([38, 0, 28] ++ secondColumn ++ [0])
      [chunkSpans 65 90] :=
  .cons (bytes := [38, 0, 28] ++ secondColumn ++ [0])
    (chunkWire 65 (plainIndex d) (by decide)) (by decide) .nil

private theorem groupsIndex (d : Nat) :
    IndexedStructsWire .canonical reader.limits (d + 5) 22 (firstBytes ++ secondBytes) [groupSpans, secondSpans] := by
  refine .cons (bytes := firstBytes) ?_ (by decide) (.cons (bytes := secondBytes) ?_ (by decide) .nil)
  · refine .cons (.structList (header := [25]) (listHeader := [28])
      (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
      (.short rfl rfl (by simp)) (chunksIndex d) (by simp [reader])) ?_
    exact .field (sizeField 1 2 22 1 (by decide)) <|
      .field (shortInt 2 3 .i64 8 22 16 1 (by decide)) <| .field (storedField 3 6 54 3 (by decide)) .stop
  · refine .cons (.structList (header := [25]) (listHeader := [28])
      (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
      (.short rfl rfl (by simp)) (secondIndex d) (by simp [reader])) ?_
    exact .field (shortInt 1 2 .i64 38 22 76 1 (by decide)) (.field (shortInt 2 3 .i64 4 22 8 1 (by decide)) .stop)

private theorem fileIndex : IndexedFieldsWire .canonical reader.limits 31 0 0 footer fileSpans := by
  refine .field (shortInt 0 1 .i32 2 21 4 1 (by decide)) ?_
  refine .cons (.structList (header := [25]) (listHeader := [44])
    (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
    (.short rfl rfl (by decide)) (schemaIndex 29) (by decide)) ?_
  refine .field (shortInt 2 3 .i64 12 22 24 1 (by decide)) ?_
  exact .cons (.structList (header := [25]) (listHeader := [44])
    (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
    (.short rfl rfl (by decide)) (groupsIndex 25) (by decide)) .stop

private theorem atSpan {α : Type} {spans : List Traversal.Field} {id : Int} {type : ValueType}
    {wire : List UInt8 → α → Prop} {value : α} (s : Nat) (bytes : List UInt8)
    (pos : spans.filter (·.id == id) = [⟨id, .payload type, s, s + bytes.length⟩])
    (data : footer.drop s = bytes ++ footer.drop (s + bytes.length))
    (body : wire bytes value) : FieldAt reader spans id type wire value :=
  ⟨s, bytes, _, pos, by rw [slice]; exact data, body⟩

private theorem rootFields : Int32SchemaFields reader rootSpans ⟨none, none, none, "s", some 1⟩ :=
  .root rfl rfl rfl (atSpan 5 [1, 115] rfl rfl (text (by decide +kernel)))
    (atSpan 8 [2] rfl rfl (.int _ (.last 2 (by decide)) (by decide) (by decide)))

private theorem leafFields : Int32SchemaFields reader leafSpans ⟨some .int32, none, some .optional, "x", none⟩ :=
  .leaf true (atSpan 11 [2] rfl rfl (.int _ (.last 2 (by decide)) (by decide) (by decide))) rfl
    (atSpan 13 [2] rfl rfl (.int _ (.last 2 (by decide)) (by decide) (by decide)))
    (atSpan 15 [1, 120] rfl rfl (text (by decide +kernel))) rfl

private theorem path : ListWire reader .binary (TextWire reader) [24, 1, 120] ["x"] :=
  ⟨[24], [1, 120], rfl, .short rfl rfl (by decide), .cons (text (by decide +kernel)) .nil, by decide⟩

private theorem columnFields : Int32ColumnFields reader columnSpans compressed.metadata := by
  have codeList : ListWire reader .i32 (IntWire reader .i32) [53, 0, 6, 16] [0, 3, 8] :=
    ⟨[53], [0, 6, 16], rfl, .short rfl rfl (by decide), codes, by decide⟩
  refine ⟨rfl, atSpan 28 [2] rfl rfl ?_, atSpan 30 [53, 0, 6, 16] rfl rfl codeList,
    atSpan 35 [24, 1, 120] rfl rfl path, atSpan 39 [2] rfl rfl ?_, atSpan 41 [16] rfl rfl ?_,
    atSpan 43 [178, 1] rfl rfl sizeWire, atSpan 46 [182, 1] rfl rfl storedWire,
    atSpan 49 [56] rfl rfl ?_, rfl, atSpan 51 [8] rfl rfl ?_, rfl, rfl⟩
  all_goals exact .int _ (VarintWire.single (by decide) (by decide)) (by decide) (by decide)

private theorem chunkFields : Int32ChunkFields reader (chunkSpans 24 53) compressed := by
  refine ⟨by simp [chunkSpans], .inl rfl, atSpan 25 [0] rfl rfl ?_, ?_, rfl, rfl, rfl, rfl⟩
  · exact .int _ (.last 0 (by decide)) (by decide) (by decide)
  · exact ⟨27, firstColumn, footer.drop 53, 31, columnSpans, rfl,
      by rw [slice]; rfl, rfl, columnIndex 30, by decide, columnFields⟩

private theorem groupFields : Int32GroupFields reader groupSpans first := by
  refine ⟨?_, atSpan 55 [178, 1] rfl rfl sizeWire, atSpan 58 [16] rfl rfl ?_, rfl,
    atSpan 60 [182, 1] rfl rfl storedWire⟩
  · exact ⟨23, 54, rfl, [28], _, footer.drop 54, _, .short rfl rfl (by simp),
      by simp [reader], chunksIndex 29, .cons chunkFields .nil, by rw [slice]; rfl, rfl⟩
  · exact .int _ (.last 16 (by decide)) (by decide) (by decide)

private theorem plainFields : Int32ColumnFields reader plainSpans plain.metadata := by
  have items : ItemsWire (IntWire reader .i32) [0, 6] [0, 3] := by
    unfold IntWire
    exact Mixed.Fixture.codes
  have tags : ListWire reader .i32 (IntWire reader .i32) [37, 0, 6] [0, 3] :=
    ⟨[37], [0, 6], rfl, .short rfl rfl (by decide), items, by decide⟩
  refine ⟨rfl, atSpan 69 [2] rfl rfl ?_, atSpan 71 [37, 0, 6] rfl rfl tags,
    atSpan 75 [24, 1, 120] rfl rfl path, atSpan 79 [0] rfl rfl ?_, atSpan 81 [8] rfl rfl ?_,
    atSpan 83 [76] rfl rfl ?_, atSpan 85 [76] rfl rfl ?_, atSpan 87 [190, 1] rfl rfl offsetWire, rfl, rfl, rfl, rfl⟩
  all_goals exact .int _ (VarintWire.single (by decide) (by decide)) (by decide) (by decide)

private theorem secondFields : Int32GroupFields reader secondSpans second := by
  have col : Int32ChunkFields reader (chunkSpans 65 90) plain := by
    refine ⟨by simp [chunkSpans], .inl rfl, atSpan 66 [0] rfl rfl ?_, ?_, rfl, rfl, rfl, rfl⟩
    · exact .int _ (.last 0 (by decide)) (by decide) (by decide)
    · exact ⟨68, secondColumn, footer.drop 90, 31, _, rfl, by rw [slice]; rfl, rfl,
        plainIndex 30, by decide, plainFields⟩
  refine ⟨?_, atSpan 92 [76] rfl rfl ?_, atSpan 94 [8] rfl rfl ?_, rfl, rfl⟩
  · exact ⟨64, 91, rfl, [28], _, footer.drop 91, _, .short rfl rfl (by simp),
      by simp [reader], secondIndex 29, .cons col .nil, by rw [slice]; rfl, rfl⟩
  all_goals exact .int _ (VarintWire.single (by decide) (by decide)) (by decide) (by decide)

public theorem fileWire : Int32MetadataWire
    ⟨Footer.fileBytes source 133 230, {}, .canonical⟩ 0 97 metadata := by
  change Int32MetadataWire reader 0 97 metadata
  refine ⟨31, footer, [], fileSpans, rfl, fileIndex, by decide, by simp [slice], rfl, ?_⟩
  refine ⟨by simp [fileSpans], atSpan 1 [4] rfl rfl ?_, ?_, atSpan 19 [24] rfl rfl ?_, ?_, rfl⟩
  · exact .int _ (.last 4 (by decide)) (by decide) (by decide)
  · exact ⟨3, 18, rfl, [44], _, footer.drop 18, _, .short rfl rfl (by decide), by decide, schemaIndex 31,
      .cons rootFields (.cons leafFields .nil), by rw [slice]; rfl, rfl⟩
  · exact .int _ (.last 24 (by decide)) (by decide) (by decide)
  · exact ⟨21, 96, rfl, [44], _, [0], _, .short rfl rfl (by decide), by decide, groupsIndex 27,
      .cons groupFields (.cons secondFields .nil), by rw [slice]; rfl, rfl⟩

end Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.Fixture
