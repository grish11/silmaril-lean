module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Bytes.Layout.ExampleBytes
import all Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Bytes.Index
import all Silmaril.Formats.Parquet.Footer.Metadata.Examples
import all Silmaril.Formats.Parquet.FlatColumn.Defs
import Silmaril.Formats.Parquet.Footer.Metadata.Wire.Compatible.Thms

/-! Reuse the original Compact spans, schema, statistics and column
indices. Only the final group size code changes. Witness the typed
fields against the modified footer slice. -/

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Bytes.Layout.Fixture

open Silmaril.Formats Silmaril.Formats.Parquet ThriftCompact ThriftCompact.Wire Footer.Wire
open Footer.Wire.Compatible (SchemaFields MetadataWire)
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Bytes.Examples
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Bytes.Layout.Examples
open FlatColumn.Expanded.OrderedInt32.Examples (shortInt chunkSpans)
open Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Bytes.Fixture
  (rootSpans leafSpans fileSpans columnSpans groupSpans shift schemaIndex columnIndex chunksIndex
    groupIndex codes orders binary)

private def shortFooter := footer.set 137 96
private def reader : Traversal.Reader := ⟨.ofList shortFooter, {}, .canonical⟩
private def shortBytes := (groupBytes true).set 53 96

private theorem groupsIndex (d : Nat) :
    IndexedStructsWire .canonical reader.limits (d + 6) 29 (groupBytes false ++ shortBytes)
      [groupSpans 0, groupSpans 55] := by
  refine .cons (bytes := groupBytes false) (groupIndex d 0 false) (by decide)
    (.cons (bytes := shortBytes) ?_ (by decide) .nil)
  refine .cons (.structList (header := [25]) (listHeader := [28])
    (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
    (.short rfl rfl (by decide)) (chunksIndex d 55 true) (by decide)) ?_
  exact .field (shortInt 1 2 .i64 49 22 98 1 (by decide)) <|
    .field (shortInt 2 3 .i64 3 22 6 1 (by decide)) <|
    .field (shortInt 3 5 .i64 53 38 106 2 (by decide)) <|
    .field (shortInt 5 6 .i64 48 22 96 1 (by decide)) .stop

set_option maxRecDepth 4096 in
private theorem fileIndex : IndexedFieldsWire .canonical reader.limits 31 0 0 shortFooter fileSpans := by
  refine .field (shortInt 0 1 .i32 2 21 4 1 (by decide)) ?_
  refine .cons (.structList (header := [25]) (listHeader := [44])
    (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
    (.short rfl rfl (by decide)) (schemaIndex 29) (by decide)) ?_
  refine .field (shortInt 2 3 .i64 6 22 12 1 (by decide)) ?_
  refine .cons (.structList (header := [25]) (listHeader := [44])
    (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
    (.short rfl rfl (by decide)) (groupsIndex 24) (by decide)) ?_
  refine .field (binary (head := 40) (FieldHeaderWire.single (delta := 2) rfl (by decide) (by decide) rfl (by decide))
    32 creatorBytes rfl (by decide)) ?_
  exact .cons (.structList (header := [25]) (listHeader := [28])
    (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
    (.short rfl rfl (by decide)) orders (by decide)) .stop

private theorem slice : reader.source.toList = shortFooter := by simp [reader]

private theorem atSpan {α : Type} {spans : List Traversal.Field} {id : Int} {type : ValueType}
    {wire : List UInt8 → α → Prop} {value : α} (s : Nat) (bytes : List UInt8)
    (pos : spans.filter (·.id == id) = [⟨id, .payload type, s, s + bytes.length⟩])
    (data : shortFooter.drop s = bytes ++ shortFooter.drop (s + bytes.length))
    (body : wire bytes value) : FieldAt reader spans id type wire value :=
  ⟨s, bytes, _, pos, by rw [slice]; exact data, body⟩

private theorem text {s : String} {len : UInt8} {bs : List UInt8}
    (eq : (Bytes.mk s.toUTF8).toList = bs) (n : len.toNat = bs.length) (small : bs.length < 128) :
    TextWire reader (len :: bs) s := by
  simp only [TextWire, eq]
  exact ⟨.binary (lengthBytes := [len]) (VarintWire.single n small) (by simp) (by omega),
    Nat.le_trans (Nat.le_of_lt small) (by decide)⟩

private theorem rootFields : SchemaFields (fun _ => .byteArray) reader rootSpans root :=
  .requiredRoot rfl rfl rfl
    (atSpan 5 [0] rfl rfl (.int _ (.last 0 (by decide)) (by decide) (by decide)))
    (atSpan 7 [6, 115, 99, 104, 101, 109, 97] rfl rfl (text (by decide +kernel) rfl (by decide)))
    (atSpan 15 [2] rfl rfl (.int _ (.last 2 (by decide)) (by decide) (by decide)))

private theorem leafFields : SchemaFields (fun _ => .byteArray) reader leafSpans
    ⟨some .byteArray, none, some .optional, "b", none⟩ :=
  .strict (.leaf true (atSpan 18 [12] rfl rfl (.int _ (.last 12 (by decide)) (by decide) (by decide))) rfl
    (atSpan 20 [2] rfl rfl (.int _ (.last 2 (by decide)) (by decide) (by decide)))
    (atSpan 22 [1, 98] rfl rfl (text (by decide +kernel) rfl (by decide))) rfl)

private theorem columnFields (b : Bool) :
    FlatColumnFields (fun _ => .byteArray) reader (columnSpans (shift b)) (chunk b).metadata := by
  let k := shift b
  have tags : ItemsWire (IntWire reader .i32) [6, 14] [3, 7] := by
    unfold IntWire
    exact codes
  have codeList : ListWire reader .i32 (IntWire reader .i32) [37, 6, 14] [3, 7] :=
    ⟨[37], [6, 14], rfl, .short rfl rfl (by decide), tags, by decide⟩
  have path : ListWire reader .binary (TextWire reader) [24, 1, 98] ["b"] :=
    ⟨[24], [1, 98], rfl, .short rfl rfl (by decide),
      .cons (bytes := [1, 98]) (text (s := "b") (by decide +kernel) rfl (by decide)) .nil, by decide⟩
  refine ⟨rfl, atSpan (k + 35) [12] rfl ?_ ?_, atSpan (k + 37) [37, 6, 14] rfl ?_ codeList,
    atSpan (k + 41) [24, 1, 98] rfl ?_ path, atSpan (k + 45) [0] rfl ?_ ?_, atSpan (k + 47) [6] rfl ?_ ?_,
    atSpan (k + 49) [98] rfl ?_ ?_, atSpan (k + 51) [98] rfl ?_ ?_,
    atSpan (k + 53) [offsetCode b] rfl ?_ ?_, rfl, rfl, rfl, rfl⟩
  all_goals cases b <;> first | rfl | exact .int _ (VarintWire.single (by decide) (by decide)) (by decide) (by decide)

private theorem chunkFields (b : Bool) :
    FlatChunkFields (fun _ => .byteArray) reader (chunkSpans (shift b + 31) (shift b + 74)) (chunk b) := by
  let k := shift b
  refine ⟨by simp [chunkSpans], .inl rfl, atSpan (k + 32) [0] rfl (by cases b <;> rfl) ?_, ?_, rfl, rfl, rfl, rfl⟩
  · cases b <;> exact .int _ (.last 0 (by decide)) (by decide) (by decide)
  · exact ⟨k + 34, columnBytes b, shortFooter.drop (k + 74), 31, columnSpans k, rfl,
      by rw [slice]; cases b <;> rfl, rfl, columnIndex 29 k b, by change 10 ≤ reader.limits.maxStructFields; decide,
      columnFields b⟩

private theorem groupFields (b : Bool) :
    FlatGroupFields (fun _ => .byteArray) reader (groupSpans (shift b))
      {rg b with totalCompressedSize := some (if b then 48 else 49)} := by
  let k := shift b
  refine ⟨?_, atSpan (k + 76) [98] rfl ?_ ?_, atSpan (k + 78) [6] rfl ?_ ?_,
    atSpan (k + 80) [offsetCode b] rfl ?_ ?_, atSpan (k + 82) [if b then 96 else 98] rfl ?_ ?_⟩
  · exact ⟨k + 30, k + 75, rfl, [28], _, shortFooter.drop (k + 75), _, .short rfl rfl (by change 1 < 15; decide),
      by change 1 ≤ reader.limits.maxCollectionSize; decide, chunksIndex 28 k b, .cons (chunkFields b) .nil,
      by rw [slice]; cases b <;> rfl, rfl⟩
  all_goals cases b <;> first | rfl | exact .int _ (VarintWire.single (by decide) (by decide)) (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem payload : Footer.fileBytes shortSource 102 281 = Bytes.ofList shortFooter := by
  apply Bytes.ext
  simp only [Footer.fileBytes, Bytes.toList, ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]
  change (shortSource.toList.drop 102).take 179 = (Bytes.ofList shortFooter).toList
  simp only [shortSource, source, Bytes.toList_ofList]
  rfl

set_option maxRecDepth 4096 in
public theorem fileWire : MetadataWire (fun _ => .byteArray)
    ⟨Footer.fileBytes shortSource 102 281, {}, .canonical⟩ 0 179 shortMetadata := by
  rw [payload]
  change MetadataWire (fun _ => .byteArray) reader 0 179 shortMetadata
  refine ⟨31, shortFooter, [], fileSpans, rfl, fileIndex, by decide, by simp [slice], rfl, ?_⟩
  refine ⟨by simp [fileSpans], atSpan 1 [4] rfl rfl ?_, ?_, atSpan 26 [12] rfl rfl ?_, ?_, ?_⟩
  · exact .int _ (.last 4 (by decide)) (by decide) (by decide)
  · exact ⟨3, 25, rfl, [44], _, shortFooter.drop 25, _, .short rfl rfl (by decide), by decide, schemaIndex 31,
      .cons rootFields (.cons leafFields .nil), by rw [slice]; rfl, rfl⟩
  · exact .int _ (.last 12 (by decide)) (by decide) (by decide)
  · exact ⟨28, 139, rfl, [44], _, shortFooter.drop 139, _, .short rfl rfl (by decide), by decide, groupsIndex 26,
      .cons (groupFields false) (.cons (groupFields true) .nil), by rw [slice]; rfl, rfl⟩
  · exact atSpan 140 (32 :: creatorBytes) rfl rfl (text (by decide +kernel) rfl (by decide))

set_option maxRecDepth 4096 in
public theorem fileFramed : Footer.Framed 179 shortSource ⟨102, 281⟩ := by
  have size : shortSource.length = 289 := by
    simp only [shortSource, source, Bytes.toList_ofList, Bytes.length_ofList, List.length_set]
    rfl
  have bytes (i j : Nat) : (Footer.fileBytes shortSource i j).toList =
      (shortSource.toList.drop i).take (j - i) := by
    simp only [Footer.fileBytes, Bytes.toList, ByteArray.data_extract, Array.toList_extract,
      List.extract_eq_take_drop]
  have len : Footer.footerLength shortSource = 179 := by
    rw [Footer.footerLength, size, bytes, shortSource, Bytes.toList_ofList, source, Bytes.toList_ofList]
    change KBytes.leVal [179, 0, 0, 0] = 179
    decide +kernel
  refine ⟨?_, ?_, by decide, by decide, size.symm, len.symm, len.le⟩
  · apply Bytes.ext
    rw [bytes, shortSource, Bytes.toList_ofList, source, Bytes.toList_ofList, Footer.magic, Bytes.toList_ofList]
    rfl
  · apply Bytes.ext
    rw [size, bytes, shortSource, Bytes.toList_ofList, source, Bytes.toList_ofList, Footer.magic, Bytes.toList_ofList]
    rfl

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Bytes.Layout.Fixture
