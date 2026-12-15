module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Layout.ExampleBytes
import all Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Footer
import all Silmaril.Formats.Parquet.Footer.Metadata.Examples
import all Silmaril.Formats.Parquet.FlatColumn.Defs
import Silmaril.Formats.Parquet.Footer.Metadata.Wire.Compatible.Thms

/-! Reuse the original Compact spans, schema, statistics and column
indices. Only one size code in the final group changes. Witness the typed
fields against the modified footer slice. -/

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Layout.Fixture

open Silmaril.Formats Silmaril.Formats.Parquet ThriftCompact ThriftCompact.Wire Footer.Wire
open Footer.Wire.Compatible (SchemaFields MetadataWire)
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Examples
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Layout.Examples
open FlatColumn.Expanded.OrderedInt32.Examples (shortInt chunkSpans)
open Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Fixture
  (rootSpans leafSpans fileSpans columnSpans groupSpans shift schemaIndex columnIndex chunksIndex
    groupIndex codes orders binary)

variable (stored : Bool)

private def shortFooter :=
  (footer.set 127 (if stored then 84 else 82)).set 133 (if stored then 82 else 84)
private def reader : Traversal.Reader := ⟨.ofList (shortFooter stored), {}, .canonical⟩
private def shortBytes :=
  ((groupBytes true).set 45 (if stored then 84 else 82)).set 51 (if stored then 82 else 84)

private theorem groupsIndex (d : Nat) :
    IndexedStructsWire .canonical (reader stored).limits (d + 6) 29 (groupBytes false ++ shortBytes stored)
      [groupSpans 0, groupSpans 53] := by
  refine .cons (bytes := groupBytes false) (groupIndex d 0 false) (by decide +revert)
    (.cons (bytes := shortBytes stored) ?_ (by decide +revert) .nil)
  refine .cons (.structList (header := [25]) (listHeader := [28])
    (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
    (.short rfl rfl (by decide)) (chunksIndex d 53 true) (by decide)) ?_
  exact .field (shortInt 1 2 .i64 (if stored then 42 else 41) 22 (if stored then 84 else 82) 1 (by cases stored <;> decide)) <|
    .field (shortInt 2 3 .i64 3 22 6 1 (by decide)) <|
    .field (shortInt 3 5 .i64 46 38 92 2 (by decide)) <|
    .field (shortInt 5 6 .i64 (if stored then 41 else 42) 22 (if stored then 82 else 84) 1 (by cases stored <;> decide)) .stop

set_option maxRecDepth 4096 in
private theorem fileIndex : IndexedFieldsWire .canonical (reader stored).limits 31 0 0 (shortFooter stored) fileSpans := by
  refine .field (shortInt 0 1 .i32 2 21 4 1 (by decide)) ?_
  refine .cons (.structList (header := [25]) (listHeader := [44])
    (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
    (.short rfl rfl (by decide)) (schemaIndex 29) (by decide)) ?_
  refine .field (shortInt 2 3 .i64 6 22 12 1 (by decide)) ?_
  refine .cons (.structList (header := [25]) (listHeader := [44])
    (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
    (.short rfl rfl (by decide)) (groupsIndex stored 24) (by decide +revert)) ?_
  refine .field (binary (head := 40) (FieldHeaderWire.single (delta := 2) rfl (by decide) (by decide) rfl (by decide))
    32 creatorBytes rfl (by decide)) ?_
  exact .cons (.structList (header := [25]) (listHeader := [28])
    (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
    (.short rfl rfl (by decide)) orders (by decide)) .stop

private theorem slice : (reader stored).source.toList = shortFooter stored := by simp [reader]

private theorem atSpan {α : Type} {spans : List Traversal.Field} {id : Int} {type : ValueType}
    {wire : List UInt8 → α → Prop} {value : α} (s : Nat) (bytes : List UInt8)
    (pos : spans.filter (·.id == id) = [⟨id, .payload type, s, s + bytes.length⟩])
    (data : (shortFooter stored).drop s = bytes ++ (shortFooter stored).drop (s + bytes.length))
    (body : wire bytes value) : FieldAt (reader stored) spans id type wire value :=
  ⟨s, bytes, _, pos, by rw [slice]; exact data, body⟩

private theorem text {s : String} {len : UInt8} {bs : List UInt8}
    (eq : (Bytes.mk s.toUTF8).toList = bs) (n : len.toNat = bs.length) (small : bs.length < 128) :
    TextWire (reader stored) (len :: bs) s := by
  simp only [TextWire, eq]
  exact ⟨.binary (lengthBytes := [len]) (VarintWire.single n small) (by simp) (by omega),
    Nat.le_trans (Nat.le_of_lt small) (by decide +revert)⟩

private theorem rootFields : SchemaFields (fun _ => .int64) (reader stored) rootSpans root :=
  .requiredRoot rfl rfl rfl
    (atSpan stored 5 [0] rfl rfl (.int _ (.last 0 (by decide)) (by decide) (by decide)))
    (atSpan stored 7 [6, 115, 99, 104, 101, 109, 97] rfl rfl (text stored (by decide +kernel) rfl (by decide)))
    (atSpan stored 15 [2] rfl rfl (.int _ (.last 2 (by decide)) (by decide) (by decide)))

private theorem leafFields : SchemaFields (fun _ => .int64) (reader stored) leafSpans
    ⟨some .int64, none, some .optional, "i", none⟩ :=
  .strict (.leaf true (atSpan stored 18 [4] rfl rfl (.int _ (.last 4 (by decide)) (by decide) (by decide))) rfl
    (atSpan stored 20 [2] rfl rfl (.int _ (.last 2 (by decide)) (by decide) (by decide)))
    (atSpan stored 22 [1, 105] rfl rfl (text stored (by decide +kernel) rfl (by decide))) rfl)

private theorem columnFields (b : Bool) :
    FlatColumnFields (fun _ => .int64) (reader stored) (columnSpans (shift b)) (chunk b).metadata := by
  let k := shift b
  have tags : ItemsWire (IntWire (reader stored) .i32) [6, 18] [3, 9] := by
    unfold IntWire
    exact codes
  have codeList : ListWire (reader stored) .i32 (IntWire (reader stored) .i32) [37, 6, 18] [3, 9] :=
    ⟨[37], [6, 18], rfl, .short rfl rfl (by decide), tags, by dsimp only [reader]; decide⟩
  have path : ListWire (reader stored) .binary (TextWire (reader stored)) [24, 1, 105] ["i"] :=
    ⟨[24], [1, 105], rfl, .short rfl rfl (by decide),
      .cons (bytes := [1, 105]) (text stored (s := "i") (by decide +kernel) rfl (by decide)) .nil,
      by dsimp only [reader]; decide⟩
  refine ⟨rfl, atSpan stored (k + 35) [4] rfl ?_ ?_, atSpan stored (k + 37) [37, 6, 18] rfl ?_ codeList,
    atSpan stored (k + 41) [24, 1, 105] rfl ?_ path, atSpan stored (k + 45) [0] rfl ?_ ?_, atSpan stored (k + 47) [6] rfl ?_ ?_,
    atSpan stored (k + 49) [84] rfl ?_ ?_, atSpan stored (k + 51) [84] rfl ?_ ?_,
    atSpan stored (k + 53) [offsetCode b] rfl ?_ ?_, rfl, rfl, rfl, rfl⟩
  all_goals cases b <;> first | rfl | exact .int _ (VarintWire.single (by decide) (by decide)) (by decide) (by decide)

private theorem chunkFields (b : Bool) :
    FlatChunkFields (fun _ => .int64) (reader stored) (chunkSpans (shift b + 31) (shift b + 72)) (chunk b) := by
  let k := shift b
  refine ⟨by simp [chunkSpans], .inl rfl, atSpan stored (k + 32) [0] rfl (by cases b <;> rfl) ?_, ?_, rfl, rfl, rfl, rfl⟩
  · cases b <;> exact .int _ (.last 0 (by decide)) (by decide) (by decide)
  · exact ⟨k + 34, columnBytes b, (shortFooter stored).drop (k + 72), 31, columnSpans k, rfl,
      by rw [slice]; cases b <;> rfl, rfl, columnIndex 29 k b,
      by change 10 ≤ (reader stored).limits.maxStructFields; decide +revert,
      columnFields stored b⟩

private theorem groupFields (b : Bool) :
    FlatGroupFields (fun _ => .int64) (reader stored) (groupSpans (shift b))
      (reportedGroup stored b) := by
  let k := shift b
  refine ⟨?_, atSpan stored (k + 74) [if b && !stored then 82 else 84] rfl ?_ ?_, atSpan stored (k + 76) [6] rfl ?_ ?_,
    atSpan stored (k + 78) [offsetCode b] rfl ?_ ?_, atSpan stored (k + 80) [if b && stored then 82 else 84] rfl ?_ ?_⟩
  · exact ⟨k + 30, k + 73, rfl, [28], _, (shortFooter stored).drop (k + 73), _, .short rfl rfl (by change 1 < 15; decide),
      by change 1 ≤ (reader stored).limits.maxCollectionSize; decide +revert,
      chunksIndex 28 k b, .cons (chunkFields stored b) .nil,
      by rw [slice]; cases b <;> rfl, rfl⟩
  all_goals cases b <;> cases stored <;>
    first | rfl | exact .int _ (VarintWire.single (by decide) (by decide)) (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem payload : Footer.fileBytes (shortSource stored) 88 263 = Bytes.ofList (shortFooter stored) := by
  apply Bytes.ext
  simp only [Footer.fileBytes, Bytes.toList, ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]
  change ((shortSource stored).toList.drop 88).take 175 = (Bytes.ofList (shortFooter stored)).toList
  simp only [shortSource, source, Bytes.toList_ofList]
  cases stored <;> rfl

set_option maxRecDepth 4096 in
public theorem fileWire : MetadataWire (fun _ => .int64)
    ⟨Footer.fileBytes (shortSource stored) 88 263, {}, .canonical⟩ 0 175 (shortMetadata stored) := by
  rw [payload]
  change MetadataWire (fun _ => .int64) (reader stored) 0 175 (shortMetadata stored)
  refine ⟨31, shortFooter stored, [], fileSpans, rfl, fileIndex stored, by decide +revert, by simp [slice], rfl, ?_⟩
  refine ⟨by simp [fileSpans], atSpan stored 1 [4] rfl rfl ?_, ?_, atSpan stored 26 [12] rfl rfl ?_, ?_, ?_⟩
  · exact .int _ (.last 4 (by decide)) (by decide) (by decide +revert)
  · exact ⟨3, 25, rfl, [44], _, (shortFooter stored).drop 25, _, .short rfl rfl (by decide), by decide +revert, schemaIndex 31,
      .cons (rootFields stored) (.cons (leafFields stored) .nil), by rw [slice]; rfl, rfl⟩
  · exact .int _ (.last 12 (by decide)) (by decide) (by decide +revert)
  · exact ⟨28, 135, rfl, [44], _, (shortFooter stored).drop 135, _, .short rfl rfl (by decide), by decide +revert,
      groupsIndex stored 26,
      .cons (groupFields stored false) (.cons (groupFields stored true) .nil), by rw [slice]; rfl, rfl⟩
  · exact atSpan stored 136 (32 :: creatorBytes) rfl rfl (text stored (by decide +kernel) rfl (by decide))

set_option maxRecDepth 4096 in
public theorem fileFramed : Footer.Framed 175 (shortSource stored) ⟨88, 263⟩ := by
  have size : (shortSource stored).length = 271 := by
    simp only [shortSource, source, Bytes.toList_ofList, Bytes.length_ofList, List.length_set]
    rfl
  have bytes (i j : Nat) : (Footer.fileBytes (shortSource stored) i j).toList =
      ((shortSource stored).toList.drop i).take (j - i) := by
    simp only [Footer.fileBytes, Bytes.toList, ByteArray.data_extract, Array.toList_extract,
      List.extract_eq_take_drop]
  have len : Footer.footerLength (shortSource stored) = 175 := by
    rw [Footer.footerLength, size, bytes, shortSource, Bytes.toList_ofList, source, Bytes.toList_ofList]
    cases stored <;> change KBytes.leVal [175, 0, 0, 0] = 175
    all_goals decide +kernel
  refine ⟨?_, ?_, by decide, by decide, size.symm, len.symm, len.le⟩
  · apply Bytes.ext
    rw [bytes, shortSource, Bytes.toList_ofList, source, Bytes.toList_ofList, Footer.magic, Bytes.toList_ofList]
    cases stored <;> rfl
  · apply Bytes.ext
    rw [size, bytes, shortSource, Bytes.toList_ofList, source, Bytes.toList_ofList, Footer.magic, Bytes.toList_ofList]
    cases stored <;> rfl

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Layout.Fixture
