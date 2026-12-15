module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.ExampleBytes
import all Silmaril.Formats.Parquet.Footer.Metadata.Examples

/-! Structural indices and typed fields for the 93-byte strict footer.
All offsets here are relative to the original footer slice. -/

namespace Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Fixture

open Silmaril.Formats Silmaril.Formats.Parquet ThriftCompact ThriftCompact.Wire Footer.Wire
open Snapshot.FlatInt32Dictionary.V2 Snapshot.FlatInt32Dictionary.V2.Examples
open FlatColumn.Expanded.OrderedInt32.Examples (shortInt singlePath chunkSpans chunkWire)

private def reader : Traversal.Reader := ⟨Footer.fileBytes source 86 179, {}, .canonical⟩
private theorem slice : reader.source.toList = footer := by decide +kernel

private def rootSpans : List Traversal.Field := [⟨4, .payload .binary, 5, 7⟩, ⟨5, .payload .i32, 8, 9⟩]
private def leafSpans : List Traversal.Field :=
  [⟨1, .payload .i32, 11, 12⟩, ⟨3, .payload .i32, 13, 14⟩, ⟨4, .payload .binary, 15, 17⟩]
private def columnSpans (s : Nat) : List Traversal.Field :=
  [⟨1, .payload .i32, s + 1, s + 2⟩, ⟨2, .payload .list, s + 3, s + 7⟩, ⟨3, .payload .list, s + 8, s + 11⟩,
   ⟨4, .payload .i32, s + 12, s + 13⟩, ⟨5, .payload .i64, s + 14, s + 15⟩, ⟨6, .payload .i64, s + 16, s + 17⟩,
   ⟨7, .payload .i64, s + 18, s + 19⟩, ⟨9, .payload .i64, s + 20, s + 21⟩, ⟨11, .payload .i64, s + 22, s + 23⟩]
private def groupSpans (s : Nat) : List Traversal.Field :=
  [⟨1, .payload .list, s + 1, s + 30⟩, ⟨2, .payload .i64, s + 31, s + 32⟩, ⟨3, .payload .i64, s + 33, s + 34⟩]
private def fileSpans : List Traversal.Field :=
  [⟨1, .payload .i32, 1, 2⟩, ⟨2, .payload .list, 3, 18⟩, ⟨3, .payload .i64, 19, 20⟩, ⟨4, .payload .list, 21, 92⟩]

private theorem schemaIndex (d : Nat) :
    IndexedStructsWire .canonical reader.limits (d + 1) 4 ((footer.drop 4).take 14) [rootSpans, leafSpans] := by
  refine .cons (bytes := [72, 1, 115, 21, 2, 0]) ?_ (by decide)
    (.cons (bytes := [21, 2, 37, 0, 24, 1, 120, 0]) ?_ (by decide) .nil)
  · refine .field (.value (v := .binary [115]) (header := [72]) (payload := [1, 115])
      (FieldHeaderWire.single (delta := 4) rfl (by decide) (by decide) rfl (by decide))
      (.binary (lengthBytes := [1]) (.last 1 (by decide)) (by decide) (by decide))
      (by simp [Value.Fits, reader])) ?_
    exact .field (shortInt 4 5 .i32 1 21 2 1 (by decide)) .stop
  · refine .field (shortInt 0 1 .i32 1 21 2 1 (by decide)) (.field (shortInt 1 3 .i32 0 37 0 2 (by decide)) ?_)
    exact .field (.value (v := .binary [120]) (header := [24]) (payload := [1, 120])
      (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
      (.binary (lengthBytes := [1]) (.last 1 (by decide)) (by decide) (by decide))
      (by change 1 ≤ reader.limits.maxBinaryBytes; decide)) .stop

private theorem codes : ItemsWire (IntWire reader .i32) [0, 6, 16] [0, 3, 8] := by
  refine .cons (bytes := [0]) ?_ (.cons (bytes := [6]) ?_ (.cons (bytes := [16]) ?_ .nil))
  all_goals exact .int _ (VarintWire.single (by decide) (by decide)) (by decide) (by decide)

private theorem encodings (d : Nat) :
    FieldWire .canonical reader.limits (d + 1) 1 2 [25] [53, 0, 6, 16] (.payload .list) := by
  refine .list (listHeader := [53]) (body := [0, 6, 16]) (type := .i32)
    (xs := [.int .i32 0, .int .i32 3, .int .i32 8])
    (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
    (.short rfl rfl (by decide)) ?_ (by decide) (by simp [Value.fieldType, Value.Fits])
  exact ItemsWire.map (Value.int .i32) codes

private theorem columnIndex (d s : Nat) (b : Bool) :
    IndexedFieldsWire .canonical reader.limits (d + 1) 0 s (columnBytes b) (columnSpans s) :=
  .field (shortInt 0 1 .i32 1 21 2 1 (by decide)) <|
  .field (encodings d) <| .field (singlePath d 120) <|
  .field (shortInt 3 4 .i32 0 21 0 1 (by decide)) <|
  .field (shortInt 4 5 .i64 1 22 2 1 (by decide)) <|
  .field (shortInt 5 6 .i64 41 22 82 1 (by decide)) <|
  .field (shortInt 6 7 .i64 41 22 82 1 (by decide)) <|
  .field (shortInt 7 9 .i64 (start b + 17) 38 (if b then 124 else 42) 2 (by cases b <;> decide)) <|
  .field (shortInt 9 11 .i64 (start b) 38 (if b then 90 else 8) 2 (by cases b <;> decide)) .stop

private theorem chunksIndex (d s : Nat) (b : Bool) :
    IndexedStructsWire .canonical reader.limits (d + 3) (s + 2) ([38, 0, 28] ++ columnBytes b ++ [0])
      [chunkSpans (s + 2) (s + 29)] :=
  .cons (bytes := [38, 0, 28] ++ columnBytes b ++ [0])
    (chunkWire (s + 2) (columnIndex d (s + 5) b) (by change 9 ≤ reader.limits.maxStructFields; decide))
    (by change 2 ≤ reader.limits.maxStructFields; decide) .nil

private theorem groupIndex (d s : Nat) (b : Bool) :
    IndexedFieldsWire .canonical reader.limits (d + 4) 0 s (groupBytes b) (groupSpans s) := by
  refine .cons (.structList (header := [25]) (listHeader := [28])
    (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
    (.short rfl rfl (by simp)) (chunksIndex d s b) (by simp [reader])) ?_
  exact .field (shortInt 1 2 .i64 41 22 82 1 (by decide)) (.field (shortInt 2 3 .i64 1 22 2 1 (by decide)) .stop)

private theorem groupsIndex (d : Nat) :
    IndexedStructsWire .canonical reader.limits (d + 5) 22 (groupBytes false ++ groupBytes true)
      [groupSpans 22, groupSpans 57] :=
  .cons (groupIndex d 22 false) (by decide) (.cons (bytes := groupBytes true) (groupIndex d 57 true) (by decide) .nil)

private theorem fileIndex : IndexedFieldsWire .canonical reader.limits 31 0 0 footer fileSpans := by
  refine .field (shortInt 0 1 .i32 2 21 4 1 (by decide)) ?_
  refine .cons (.structList (header := [25]) (listHeader := [44])
    (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
    (.short rfl rfl (by decide)) (schemaIndex 29) (by decide)) ?_
  refine .field (shortInt 2 3 .i64 2 22 4 1 (by decide)) ?_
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
  simp only [TextWire, eq]
  exact ⟨.binary (lengthBytes := [1]) (.last 1 (by decide)) (by decide) (by simp), by simp [reader]⟩

private theorem rootFields : Int32SchemaFields reader rootSpans ⟨none, none, none, "s", some 1⟩ :=
  .root rfl rfl rfl (atSpan 5 [1, 115] rfl rfl (text (by decide +kernel)))
    (atSpan 8 [2] rfl rfl (.int _ (.last 2 (by decide)) (by decide) (by decide)))

private theorem leafFields : Int32SchemaFields reader leafSpans ⟨some .int32, none, some .required, "x", none⟩ :=
  .leaf false (atSpan 11 [2] rfl rfl (.int _ (.last 2 (by decide)) (by decide) (by decide))) rfl
    (atSpan 13 [0] rfl rfl (.int _ (.last 0 (by decide)) (by decide) (by decide)))
    (atSpan 15 [1, 120] rfl rfl (text (by decide +kernel))) rfl

private def offset (b : Bool) : Nat := if b then 57 else 22

private theorem columnFields (b : Bool) :
    Int32ColumnFields reader (columnSpans (offset b + 5)) (chunk b).metadata := by
  let s := offset b + 5
  have codeList : ListWire reader .i32 (IntWire reader .i32) [53, 0, 6, 16] [0, 3, 8] :=
    ⟨[53], [0, 6, 16], rfl, .short rfl rfl (by decide), codes, by decide⟩
  have path : ListWire reader .binary (TextWire reader) [24, 1, 120] ["x"] :=
    ⟨[24], [1, 120], rfl, .short rfl rfl (by decide), .cons (text (by decide +kernel)) .nil, by decide⟩
  refine ⟨rfl, atSpan (s + 1) [2] rfl ?_ ?_, atSpan (s + 3) [53, 0, 6, 16] rfl ?_ codeList,
    atSpan (s + 8) [24, 1, 120] rfl ?_ path, atSpan (s + 12) [0] rfl ?_ ?_,
    atSpan (s + 14) [2] rfl ?_ ?_, atSpan (s + 16) [82] rfl ?_ ?_,
    atSpan (s + 18) [82] rfl ?_ ?_, atSpan (s + 20) [if b then 124 else 42] rfl ?_ ?_, rfl,
    atSpan (s + 22) [if b then 90 else 8] rfl ?_ ?_, rfl, rfl⟩
  all_goals cases b <;> first
    | rfl
    | exact .int _ (VarintWire.single (by decide) (by decide)) (by decide) (by decide)

private theorem chunkFields (b : Bool) :
    Int32ChunkFields reader (chunkSpans (offset b + 2) (offset b + 29)) (chunk b) := by
  let s := offset b
  refine ⟨by simp [chunkSpans], .inl rfl, atSpan (s + 3) [0] rfl (by cases b <;> rfl) ?_,
    ?_, rfl, rfl, rfl, rfl⟩
  · exact .int _ (.last 0 (by decide)) (by decide) (by cases b <;> decide)
  · exact ⟨s + 5, columnBytes b, footer.drop (s + 29), 31, columnSpans (s + 5), rfl,
      by rw [slice]; cases b <;> rfl, rfl, columnIndex 30 _ b, by cases b <;> decide, columnFields b⟩

private theorem groupFields (b : Bool) :
    Int32GroupFields reader (groupSpans (offset b)) (Examples.group b) := by
  let s := offset b
  refine ⟨?_, atSpan (s + 31) [82] rfl (by cases b <;> rfl) ?_,
    atSpan (s + 33) [2] rfl (by cases b <;> rfl) ?_, rfl, rfl⟩
  · exact ⟨s + 1, s + 30, rfl, [28], _, footer.drop (s + 30), _, .short rfl rfl (by simp),
      by simp [reader], chunksIndex 29 s b, .cons (chunkFields b) .nil, by rw [slice]; cases b <;> rfl, rfl⟩
  all_goals cases b <;> exact .int _ (VarintWire.single (by decide) (by decide)) (by decide) (by decide)

public theorem fileWire : Int32MetadataWire
    ⟨Footer.fileBytes source 86 179, {}, .canonical⟩ 0 93 metadata := by
  change Int32MetadataWire reader 0 93 metadata
  refine ⟨31, footer, [], fileSpans, rfl, fileIndex, by decide, by simp [slice], rfl, ?_⟩
  refine ⟨by simp [fileSpans], atSpan 1 [4] rfl rfl ?_, ?_, atSpan 19 [4] rfl rfl ?_, ?_, rfl⟩
  · exact .int _ (.last 4 (by decide)) (by decide) (by decide)
  · exact ⟨3, 18, rfl, [44], _, footer.drop 18, _, .short rfl rfl (by decide), by decide, schemaIndex 31,
      .cons rootFields (.cons leafFields .nil), by rw [slice]; rfl, rfl⟩
  · exact .int _ (.last 4 (by decide)) (by decide) (by decide)
  · exact ⟨21, 92, rfl, [44], _, [0], _, .short rfl rfl (by decide), by decide, groupsIndex 27,
      .cons (groupFields false) (.cons (groupFields true) .nil), by rw [slice]; rfl, rfl⟩

end Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Fixture
