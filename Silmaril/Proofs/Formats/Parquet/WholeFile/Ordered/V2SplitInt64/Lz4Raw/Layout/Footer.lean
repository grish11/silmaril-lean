module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Layout.ExampleBytes
import all Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Footer
import all Silmaril.Formats.Parquet.Footer.Metadata.Examples
import all Silmaril.Formats.Parquet.FlatColumn.Defs
import Silmaril.Formats.Parquet.Footer.Metadata.Wire.Compatible.Thms

/-! Reuse the original Compact spans, schema, statistics and column
indices. Only one size code in the final group changes. Witness the typed
fields against the modified footer slice. -/

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Layout.Fixture

open Silmaril.Formats Silmaril.Formats.Parquet ThriftCompact ThriftCompact.Wire Footer.Wire
open Footer.Wire.Compatible (SchemaFields MetadataWire)
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Examples
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Layout.Examples
open FlatColumn.Expanded.OrderedInt32.Examples (shortInt chunkSpans)
open Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Fixture
  (rootSpans leafSpans fileSpans columnSpans groupSpans shift schemaIndex columnIndex chunksIndex
    groupIndex codes orders binary)

variable (compressed : Bool)

private def shortFooter :=
  (footer.set 127 (if compressed then 84 else 82)).set 133 (if compressed then 82 else 84)
private def reader : Traversal.Reader := ⟨.ofList (shortFooter compressed), {}, .canonical⟩
private def shortBytes :=
  ((groupBytes true).set 45 (if compressed then 84 else 82)).set 51 (if compressed then 82 else 84)

private theorem groupsIndex (d : Nat) :
    IndexedStructsWire .canonical (reader compressed).limits (d + 6) 29 (groupBytes false ++ shortBytes compressed)
      [groupSpans 0, groupSpans 53] := by
  refine .cons (bytes := groupBytes false) (groupIndex d 0 false) (by decide +revert)
    (.cons (bytes := shortBytes compressed) ?_ (by decide +revert) .nil)
  refine .cons (.structList (header := [25]) (listHeader := [28])
    (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
    (.short rfl rfl (by decide)) (chunksIndex d 53 true) (by decide)) ?_
  exact .field (shortInt 1 2 .i64 (if compressed then 42 else 41) 22 (if compressed then 84 else 82) 1 (by cases compressed <;> decide)) <|
    .field (shortInt 2 3 .i64 3 22 6 1 (by decide)) <|
    .field (shortInt 3 5 .i64 44 38 88 2 (by decide)) <|
    .field (shortInt 5 6 .i64 (if compressed then 41 else 42) 22 (if compressed then 82 else 84) 1 (by cases compressed <;> decide)) .stop

set_option maxRecDepth 4096 in
private theorem fileIndex : IndexedFieldsWire .canonical (reader compressed).limits 31 0 0 (shortFooter compressed) fileSpans := by
  refine .field (shortInt 0 1 .i32 2 21 4 1 (by decide)) ?_
  refine .cons (.structList (header := [25]) (listHeader := [44])
    (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
    (.short rfl rfl (by decide)) (schemaIndex 29) (by decide)) ?_
  refine .field (shortInt 2 3 .i64 8 22 16 1 (by decide)) ?_
  refine .cons (.structList (header := [25]) (listHeader := [44])
    (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
    (.short rfl rfl (by decide)) (groupsIndex compressed 24) (by decide +revert)) ?_
  refine .field (binary (head := 40) (FieldHeaderWire.single (delta := 2) rfl (by decide) (by decide) rfl (by decide))
    32 creatorBytes rfl (by decide)) ?_
  exact .cons (.structList (header := [25]) (listHeader := [28])
    (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
    (.short rfl rfl (by decide)) orders (by decide)) .stop

private theorem slice : (reader compressed).source.toList = shortFooter compressed := by simp [reader]

private theorem atSpan {α : Type} {spans : List Traversal.Field} {id : Int} {type : ValueType}
    {wire : List UInt8 → α → Prop} {value : α} (s : Nat) (bytes : List UInt8)
    (pos : spans.filter (·.id == id) = [⟨id, .payload type, s, s + bytes.length⟩])
    (data : (shortFooter compressed).drop s = bytes ++ (shortFooter compressed).drop (s + bytes.length))
    (body : wire bytes value) : FieldAt (reader compressed) spans id type wire value :=
  ⟨s, bytes, _, pos, by rw [slice]; exact data, body⟩

private theorem text {s : String} {len : UInt8} {bs : List UInt8}
    (eq : (Bytes.mk s.toUTF8).toList = bs) (n : len.toNat = bs.length) (small : bs.length < 128) :
    TextWire (reader compressed) (len :: bs) s := by
  simp only [TextWire, eq]
  exact ⟨.binary (lengthBytes := [len]) (VarintWire.single n small) (by simp) (by omega),
    Nat.le_trans (Nat.le_of_lt small) (by decide +revert)⟩

private theorem rootFields : SchemaFields (fun _ => .int64) (reader compressed) rootSpans root :=
  .requiredRoot rfl rfl rfl
    (atSpan compressed 5 [0] rfl rfl (.int _ (.last 0 (by decide)) (by decide) (by decide)))
    (atSpan compressed 7 [6, 115, 99, 104, 101, 109, 97] rfl rfl (text compressed (by decide +kernel) rfl (by decide)))
    (atSpan compressed 15 [2] rfl rfl (.int _ (.last 2 (by decide)) (by decide) (by decide)))

private theorem leafFields : SchemaFields (fun _ => .int64) (reader compressed) leafSpans
    ⟨some .int64, none, some .optional, "i", none⟩ :=
  .strict (.leaf true (atSpan compressed 18 [4] rfl rfl (.int _ (.last 4 (by decide)) (by decide) (by decide))) rfl
    (atSpan compressed 20 [2] rfl rfl (.int _ (.last 2 (by decide)) (by decide) (by decide)))
    (atSpan compressed 22 [1, 105] rfl rfl (text compressed (by decide +kernel) rfl (by decide))) rfl)

private theorem columnFields (b : Bool) :
    FlatColumnFields (fun _ => .int64) (reader compressed) (columnSpans (shift b)) (chunk b).metadata := by
  let k := shift b
  have tags : ItemsWire (IntWire (reader compressed) .i32) [6, 18] [3, 9] := by
    unfold IntWire
    exact codes
  have codeList : ListWire (reader compressed) .i32 (IntWire (reader compressed) .i32) [37, 6, 18] [3, 9] :=
    ⟨[37], [6, 18], rfl, .short rfl rfl (by decide), tags, by dsimp only [reader]; decide⟩
  have path : ListWire (reader compressed) .binary (TextWire (reader compressed)) [24, 1, 105] ["i"] :=
    ⟨[24], [1, 105], rfl, .short rfl rfl (by decide),
      .cons (bytes := [1, 105]) (text compressed (s := "i") (by decide +kernel) rfl (by decide)) .nil,
      by dsimp only [reader]; decide⟩
  refine ⟨rfl, atSpan compressed (k + 35) [4] rfl ?_ ?_, atSpan compressed (k + 37) [37, 6, 18] rfl ?_ codeList,
    atSpan compressed (k + 41) [24, 1, 105] rfl ?_ path, atSpan compressed (k + 45) [14] rfl ?_ ?_, atSpan compressed (k + 47) [code (rows b)] rfl ?_ ?_,
    atSpan compressed (k + 49) [code (expanded b)] rfl ?_ ?_, atSpan compressed (k + 51) [code (stored b)] rfl ?_ ?_,
    atSpan compressed (k + 53) [offsetCode b] rfl ?_ ?_, rfl, rfl, rfl, rfl⟩
  all_goals cases b <;> first | rfl | exact .int _ (VarintWire.single (by decide) (by decide)) (by decide) (by decide)

private theorem chunkFields (b : Bool) :
    FlatChunkFields (fun _ => .int64) (reader compressed) (chunkSpans (shift b + 31) (shift b + 72)) (chunk b) := by
  let k := shift b
  refine ⟨by simp [chunkSpans], .inl rfl, atSpan compressed (k + 32) [0] rfl (by cases b <;> rfl) ?_, ?_, rfl, rfl, rfl, rfl⟩
  · cases b <;> exact .int _ (.last 0 (by decide)) (by decide) (by decide)
  · exact ⟨k + 34, columnBytes b, (shortFooter compressed).drop (k + 72), 31, columnSpans k, rfl,
      by rw [slice]; cases b <;> rfl, rfl, columnIndex 29 k b,
      by change 10 ≤ (reader compressed).limits.maxStructFields; decide +revert,
      columnFields compressed b⟩

private theorem groupFields (b : Bool) :
    FlatGroupFields (fun _ => .int64) (reader compressed) (groupSpans (shift b))
      (reportedGroup compressed b) := by
  let k := shift b
  refine ⟨?_, atSpan compressed (k + 74) [if b && !compressed then 82 else code (expanded b)] rfl ?_ ?_, atSpan compressed (k + 76) [code (rows b)] rfl ?_ ?_,
    atSpan compressed (k + 78) [offsetCode b] rfl ?_ ?_, atSpan compressed (k + 80) [if b && compressed then 82 else code (stored b)] rfl ?_ ?_⟩
  · exact ⟨k + 30, k + 73, rfl, [28], _, (shortFooter compressed).drop (k + 73), _, .short rfl rfl (by change 1 < 15; decide),
      by change 1 ≤ (reader compressed).limits.maxCollectionSize; decide +revert,
      chunksIndex 28 k b, .cons (chunkFields compressed b) .nil,
      by rw [slice]; cases b <;> rfl, rfl⟩
  all_goals cases b <;> cases compressed <;>
    first | rfl | exact .int _ (VarintWire.single (by decide) (by decide)) (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem payload : Footer.fileBytes (shortSource compressed) 86 261 = Bytes.ofList (shortFooter compressed) := by
  apply Bytes.ext
  simp only [Footer.fileBytes, Bytes.toList, ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]
  change ((shortSource compressed).toList.drop 86).take 175 = (Bytes.ofList (shortFooter compressed)).toList
  simp only [shortSource, source, ByteStreamSplitPage.V2Int64.Lz4Raw.Examples.source, Bytes.toList_ofList]
  cases compressed <;> rfl

set_option maxRecDepth 4096 in
public theorem fileWire : MetadataWire (fun _ => .int64)
    ⟨Footer.fileBytes (shortSource compressed) 86 261, {}, .canonical⟩ 0 175 (shortMetadata compressed) := by
  rw [payload]
  change MetadataWire (fun _ => .int64) (reader compressed) 0 175 (shortMetadata compressed)
  refine ⟨31, shortFooter compressed, [], fileSpans, rfl, fileIndex compressed, by decide +revert, by simp [slice], rfl, ?_⟩
  refine ⟨by simp [fileSpans], atSpan compressed 1 [4] rfl rfl ?_, ?_, atSpan compressed 26 [16] rfl rfl ?_, ?_, ?_⟩
  · exact .int _ (.last 4 (by decide)) (by decide) (by decide +revert)
  · exact ⟨3, 25, rfl, [44], _, (shortFooter compressed).drop 25, _, .short rfl rfl (by decide), by decide +revert, schemaIndex 31,
      .cons (rootFields compressed) (.cons (leafFields compressed) .nil), by rw [slice]; rfl, rfl⟩
  · exact .int _ (.last 16 (by decide)) (by decide) (by decide +revert)
  · exact ⟨28, 135, rfl, [44], _, (shortFooter compressed).drop 135, _, .short rfl rfl (by decide), by decide +revert,
      groupsIndex compressed 26,
      .cons (groupFields compressed false) (.cons (groupFields compressed true) .nil), by rw [slice]; rfl, rfl⟩
  · exact atSpan compressed 136 (32 :: creatorBytes) rfl rfl (text compressed (by decide +kernel) rfl (by decide))

set_option maxRecDepth 4096 in
public theorem fileFramed : Footer.Framed 175 (shortSource compressed) ⟨86, 261⟩ := by
  have size : (shortSource compressed).length = 269 := by
    simp only [shortSource, source, ByteStreamSplitPage.V2Int64.Lz4Raw.Examples.source, Bytes.toList_ofList, Bytes.length_ofList, List.length_set]
    rfl
  have bytes (i j : Nat) : (Footer.fileBytes (shortSource compressed) i j).toList =
      ((shortSource compressed).toList.drop i).take (j - i) := by
    simp only [Footer.fileBytes, Bytes.toList, ByteArray.data_extract, Array.toList_extract,
      List.extract_eq_take_drop]
  have len : Footer.footerLength (shortSource compressed) = 175 := by
    rw [Footer.footerLength, size, bytes, shortSource, Bytes.toList_ofList, source, ByteStreamSplitPage.V2Int64.Lz4Raw.Examples.source, Bytes.toList_ofList]
    cases compressed <;> change KBytes.leVal [175, 0, 0, 0] = 175
    all_goals decide +kernel
  refine ⟨?_, ?_, by decide, by decide, size.symm, len.symm, len.le⟩
  · apply Bytes.ext
    rw [bytes, shortSource, Bytes.toList_ofList, source, ByteStreamSplitPage.V2Int64.Lz4Raw.Examples.source, Bytes.toList_ofList, Footer.magic, Bytes.toList_ofList]
    cases compressed <;> rfl
  · apply Bytes.ext
    rw [size, bytes, shortSource, Bytes.toList_ofList, source, ByteStreamSplitPage.V2Int64.Lz4Raw.Examples.source, Bytes.toList_ofList, Footer.magic, Bytes.toList_ofList]
    cases compressed <;> rfl

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Layout.Fixture
