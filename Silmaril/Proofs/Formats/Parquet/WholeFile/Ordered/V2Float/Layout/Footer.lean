module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Float.Layout.ExampleBytes
import all Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Float.Footer
import all Silmaril.Formats.Parquet.Footer.Metadata.Examples
import all Silmaril.Formats.Parquet.FlatColumn.Defs
import Silmaril.Formats.Parquet.Footer.Metadata.Wire.Compatible.Thms

/-! Reuse the original Compact spans, schema, statistics and column
indices. Only the final group size code changes. Witness the typed
fields against the modified footer slice. -/

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Float.Layout.Fixture

open Silmaril.Formats Silmaril.Formats.Parquet ThriftCompact ThriftCompact.Wire Footer.Wire
open Footer.Wire.Compatible (SchemaFields MetadataWire)
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Float.Examples
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Float.Layout.Examples
open FlatColumn.Expanded.OrderedInt32.Examples (shortInt chunkSpans)
open Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Float.Fixture
  (rootSpans leafSpans fileSpans columnSpans groupSpans shift schemaIndex columnIndex chunksIndex
    groupIndex codes orders binary)

private def shortFooter := footer.set 133 66
private def reader : Traversal.Reader := ⟨.ofList shortFooter, {}, .canonical⟩
private def shortBytes := (groupBytes true).set 51 66

private theorem groupsIndex (d : Nat) :
    IndexedStructsWire .canonical reader.limits (d + 6) 29 (groupBytes false ++ shortBytes)
      [groupSpans 0, groupSpans 53] := by
  refine .cons (bytes := groupBytes false) (groupIndex d 0 false) (by decide)
    (.cons (bytes := shortBytes) ?_ (by decide) .nil)
  refine .cons (.structList (header := [25]) (listHeader := [28])
    (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
    (.short rfl rfl (by decide)) (chunksIndex d 53 true) (by decide)) ?_
  exact .field (shortInt 1 2 .i64 34 22 68 1 (by decide)) <|
    .field (shortInt 2 3 .i64 3 22 6 1 (by decide)) <|
    .field (shortInt 3 5 .i64 38 38 76 2 (by decide)) <|
    .field (shortInt 5 6 .i64 33 22 66 1 (by decide)) .stop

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

private theorem rootFields : SchemaFields (fun _ => .float) reader rootSpans root :=
  .requiredRoot rfl rfl rfl
    (atSpan 5 [0] rfl rfl (.int _ (.last 0 (by decide)) (by decide) (by decide)))
    (atSpan 7 [6, 115, 99, 104, 101, 109, 97] rfl rfl (text (by decide +kernel) rfl (by decide)))
    (atSpan 15 [2] rfl rfl (.int _ (.last 2 (by decide)) (by decide) (by decide)))

private theorem leafFields : SchemaFields (fun _ => .float) reader leafSpans
    ⟨some .float, none, some .optional, "f", none⟩ :=
  .strict (.leaf true (atSpan 18 [8] rfl rfl (.int _ (.last 8 (by decide)) (by decide) (by decide))) rfl
    (atSpan 20 [2] rfl rfl (.int _ (.last 2 (by decide)) (by decide) (by decide)))
    (atSpan 22 [1, 102] rfl rfl (text (by decide +kernel) rfl (by decide))) rfl)

private theorem columnFields (b : Bool) :
    FlatColumnFields (fun _ => .float) reader (columnSpans (shift b)) (chunk b).metadata := by
  let k := shift b
  have tags : ItemsWire (IntWire reader .i32) [6, 18] [3, 9] := by
    unfold IntWire
    exact codes
  have codeList : ListWire reader .i32 (IntWire reader .i32) [37, 6, 18] [3, 9] :=
    ⟨[37], [6, 18], rfl, .short rfl rfl (by decide), tags, by decide⟩
  have path : ListWire reader .binary (TextWire reader) [24, 1, 102] ["f"] :=
    ⟨[24], [1, 102], rfl, .short rfl rfl (by decide),
      .cons (bytes := [1, 102]) (text (s := "f") (by decide +kernel) rfl (by decide)) .nil, by decide⟩
  refine ⟨rfl, atSpan (k + 35) [8] rfl ?_ ?_, atSpan (k + 37) [37, 6, 18] rfl ?_ codeList,
    atSpan (k + 41) [24, 1, 102] rfl ?_ path, atSpan (k + 45) [0] rfl ?_ ?_, atSpan (k + 47) [6] rfl ?_ ?_,
    atSpan (k + 49) [68] rfl ?_ ?_, atSpan (k + 51) [68] rfl ?_ ?_,
    atSpan (k + 53) [offsetCode b] rfl ?_ ?_, rfl, rfl, rfl, rfl⟩
  all_goals cases b <;> first | rfl | exact .int _ (VarintWire.single (by decide) (by decide)) (by decide) (by decide)

private theorem chunkFields (b : Bool) :
    FlatChunkFields (fun _ => .float) reader (chunkSpans (shift b + 31) (shift b + 72)) (chunk b) := by
  let k := shift b
  refine ⟨by simp [chunkSpans], .inl rfl, atSpan (k + 32) [0] rfl (by cases b <;> rfl) ?_, ?_, rfl, rfl, rfl, rfl⟩
  · cases b <;> exact .int _ (.last 0 (by decide)) (by decide) (by decide)
  · exact ⟨k + 34, columnBytes b, shortFooter.drop (k + 72), 31, columnSpans k, rfl,
      by rw [slice]; cases b <;> rfl, rfl, columnIndex 29 k b, by change 10 ≤ reader.limits.maxStructFields; decide,
      columnFields b⟩

private theorem groupFields (b : Bool) :
    FlatGroupFields (fun _ => .float) reader (groupSpans (shift b))
      {rg b with totalCompressedSize := some (if b then 33 else 34)} := by
  let k := shift b
  refine ⟨?_, atSpan (k + 74) [68] rfl ?_ ?_, atSpan (k + 76) [6] rfl ?_ ?_,
    atSpan (k + 78) [offsetCode b] rfl ?_ ?_, atSpan (k + 80) [if b then 66 else 68] rfl ?_ ?_⟩
  · exact ⟨k + 30, k + 73, rfl, [28], _, shortFooter.drop (k + 73), _, .short rfl rfl (by change 1 < 15; decide),
      by change 1 ≤ reader.limits.maxCollectionSize; decide, chunksIndex 28 k b, .cons (chunkFields b) .nil,
      by rw [slice]; cases b <;> rfl, rfl⟩
  all_goals cases b <;> first | rfl | exact .int _ (VarintWire.single (by decide) (by decide)) (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem payload : Footer.fileBytes shortSource 72 247 = Bytes.ofList shortFooter := by
  apply Bytes.ext
  simp only [Footer.fileBytes, Bytes.toList, ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]
  change (shortSource.toList.drop 72).take 175 = (Bytes.ofList shortFooter).toList
  simp only [shortSource, source, Bytes.toList_ofList]
  rfl

set_option maxRecDepth 4096 in
public theorem fileWire : MetadataWire (fun _ => .float)
    ⟨Footer.fileBytes shortSource 72 247, {}, .canonical⟩ 0 175 shortMetadata := by
  rw [payload]
  change MetadataWire (fun _ => .float) reader 0 175 shortMetadata
  refine ⟨31, shortFooter, [], fileSpans, rfl, fileIndex, by decide, by simp [slice], rfl, ?_⟩
  refine ⟨by simp [fileSpans], atSpan 1 [4] rfl rfl ?_, ?_, atSpan 26 [12] rfl rfl ?_, ?_, ?_⟩
  · exact .int _ (.last 4 (by decide)) (by decide) (by decide)
  · exact ⟨3, 25, rfl, [44], _, shortFooter.drop 25, _, .short rfl rfl (by decide), by decide, schemaIndex 31,
      .cons rootFields (.cons leafFields .nil), by rw [slice]; rfl, rfl⟩
  · exact .int _ (.last 12 (by decide)) (by decide) (by decide)
  · exact ⟨28, 135, rfl, [44], _, shortFooter.drop 135, _, .short rfl rfl (by decide), by decide, groupsIndex 26,
      .cons (groupFields false) (.cons (groupFields true) .nil), by rw [slice]; rfl, rfl⟩
  · exact atSpan 136 (32 :: creatorBytes) rfl rfl (text (by decide +kernel) rfl (by decide))

set_option maxRecDepth 4096 in
public theorem fileFramed : Footer.Framed 175 shortSource ⟨72, 247⟩ := by
  have size : shortSource.length = 255 := by
    simp only [shortSource, source, Bytes.toList_ofList, Bytes.length_ofList, List.length_set]
    rfl
  have bytes (i j : Nat) : (Footer.fileBytes shortSource i j).toList =
      (shortSource.toList.drop i).take (j - i) := by
    simp only [Footer.fileBytes, Bytes.toList, ByteArray.data_extract, Array.toList_extract,
      List.extract_eq_take_drop]
  have len : Footer.footerLength shortSource = 175 := by
    rw [Footer.footerLength, size, bytes, shortSource, Bytes.toList_ofList, source, Bytes.toList_ofList]
    change KBytes.leVal [175, 0, 0, 0] = 175
    decide +kernel
  refine ⟨?_, ?_, by decide, by decide, size.symm, len.symm, len.le⟩
  · apply Bytes.ext
    rw [bytes, shortSource, Bytes.toList_ofList, source, Bytes.toList_ofList, Footer.magic, Bytes.toList_ofList]
    rfl
  · apply Bytes.ext
    rw [size, bytes, shortSource, Bytes.toList_ofList, source, Bytes.toList_ofList, Footer.magic, Bytes.toList_ofList]
    rfl

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Float.Layout.Fixture
