module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable.Examples
public import Silmaril.Formats.ThriftCompact.Wire.Collection.Thms
public import Silmaril.Formats.ThriftCompact.Wire.Indexed.Thms
import Silmaril.Formats.ThriftCompact.Wire.Thms
import all Batteries.Data.Except
import all Silmaril.Formats.ThriftCompact.Traversal.Defs
import all Silmaril.Formats.Parquet.Footer.Metadata.Defs

/-! Compact lists on the original footer slice of the z, y projection. -/

public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.OrderedInt32.Examples

open ThriftCompact ThriftCompact.Wire

@[expose] def footerReader : Traversal.Reader :=
  ⟨Footer.fileBytes source 106 234, {}, .canonical⟩

private theorem slice : footerReader.source.toList = footerBytes := by decide +kernel

private theorem structHeader (offset : Nat) (byte : UInt8) (count : Nat)
    (header : CollectionHeaderWire .canonical .struct [byte] count)
    (fits : count ≤ footerReader.limits.maxCollectionSize)
    (pos : footerBytes.drop offset = byte :: footerBytes.drop (offset + 1)) :
    readCollectionHeader footerReader.mode footerReader.limits.maxCollectionSize footerReader.source offset =
      .ok (⟨count, .struct⟩, offset + 1) :=
  readCollectionHeader_wire header fits (by rw [slice]; exact pos)

/-- Schema (root and three leaves), row groups and column chunks, in that order. -/
theorem structHeaders :
    let read := readCollectionHeader footerReader.mode footerReader.limits.maxCollectionSize footerReader.source
    read 3 = .ok (⟨4, .struct⟩, 4) ∧ read 42 = .ok (⟨1, .struct⟩, 43) ∧ read 44 = .ok (⟨3, .struct⟩, 45) :=
  ⟨structHeader 3 76 4 (.short rfl rfl (by decide)) (by decide) rfl,
    structHeader 42 28 1 (.short rfl rfl (by decide)) (by decide) rfl,
    structHeader 44 60 3 (.short rfl rfl (by decide)) (by decide) rfl⟩

private def schemaRoot : List (Int × Value) :=
  [(4, .binary [115, 99, 104, 101, 109, 97]), (5, .int .i32 3)]

private def schemaLeaf (optional : Bool) (name : UInt8) : List (Int × Value) :=
  [(1, .int .i32 1), (3, .int .i32 (if optional then 1 else 0)), (4, .binary [name])]

private theorem rootWire :
    FieldsWire .canonical 0 [72, 6, 115, 99, 104, 101, 109, 97, 21, 6, 0] schemaRoot := by
  refine .field (header := [72]) (payload := [6, 115, 99, 104, 101, 109, 97]) (rest := [21, 6, 0])
    (FieldHeaderWire.single (delta := 4) rfl (by decide) (by decide) rfl (by decide)) ?_
    (FieldsWire.i32 21 6 1 (by decide) (.stop 5))
  exact .binary (lengthBytes := [6]) (.last 6 (by decide)) (by decide) (by decide)

private theorem leafWire (optional : Bool) (name : UInt8) :
    FieldsWire .canonical 0 [21, 2, 37, if optional then 2 else 0, 24, 1, name, 0]
      (schemaLeaf optional name) := by
  refine FieldsWire.i32 21 2 1 (by decide) (FieldsWire.i32 37 _ 2 (by cases optional <;> decide) ?_)
  refine .field (header := [24]) (payload := [1, name]) (rest := [0])
    (FieldHeaderWire.single (delta := 1) rfl (by decide) (by simp [Value.tag]) rfl (by decide)) ?_ (.stop 4)
  exact .binary (lengthBytes := [1]) (.last 1 (by decide)) (by decide) (by simp)

/-- Field 2 of FileMetaData contains the root, optional y, required x and
optional z. The cursor stops just before the file row count. -/
theorem schemaList :
    skipField footerReader (footerReader.limits.maxDepth - 1) (.payload .list) 3 = .ok ((), 39) := by
  let xs : List Value := [.struct schemaRoot, .struct (schemaLeaf true 121),
    .struct (schemaLeaf false 120), .struct (schemaLeaf true 122)]
  let payload := (footerBytes.drop 4).take 35
  have items : ItemsWire (PayloadWire .canonical) payload xs :=
    .cons (PayloadWire.struct rootWire) (.cons (PayloadWire.struct (leafWire true 121))
      (.cons (PayloadWire.struct (leafWire false 120)) (.cons (PayloadWire.struct (leafWire true 122)) .nil)))
  have at_ : footerReader.source.toList.drop 3 = [76] ++ payload ++ footerBytes.drop 39 := by
    rw [slice]
    rfl
  refine skipList_wire (reader := footerReader) (type := .struct) (depth := 30)
    (.short rfl rfl (by decide)) items (by decide) ?_ at_
  simp [xs, schemaRoot, schemaLeaf, Value.fieldType, Value.Fits, FieldsFit, footerReader]

/-- The enclosing structural pass records the same payload span for field 2. -/
theorem schemaSpan :
    (Traversal.readStruct footerReader 0).map (fun (fields, _) =>
      fields[1]?.map (fun f => (f.id, f.type, f.start, f.stop))) =
      .ok (some (2, .payload .list, 3, 39)) := by decide +kernel

/-- Two levels reach the list but leave no depth for the root schema struct. -/
theorem schemaDepthLimit :
    (Traversal.readStruct { footerReader with limits.maxDepth := 2 } 0).map Prod.snd =
      .error .depthLimit := by decide +kernel

private theorem encodingWire :
    ItemsWire (fun bytes n => PayloadWire .canonical bytes (.int .i32 n)) [0, 6] [0, 3] := by
  refine .cons (bytes := [0]) ?_ (.cons (bytes := [6]) ?_ .nil)
  all_goals exact .int .i32 (VarintWire.single (by decide) (by decide)) (by decide) (by decide)

/-- The three footer encoding lists each contain PLAIN and RLE. The
next cursor points to the path field, three octets after the list starts. -/
theorem encodingLists (offset : Nat) (pos : offset ∈ [51, 76, 101]) :
    Traversal.readList footerReader Footer.MetadataError.traversal .i32 (fun i =>
      ((readSigned .i32 footerReader.mode footerReader.source i).mapError Traversal.Error.compact).mapError
        Footer.MetadataError.traversal) offset = .ok ([0, 3], offset + 3) := by
  change Footer.list footerReader .i32 (Footer.integer footerReader .i32) offset = _
  have at_ : footerReader.source.toList.drop offset = [37] ++ [0, 6] ++ footerBytes.drop (offset + 3) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at pos
    rw [slice]
    rcases pos with rfl | rfl | rfl <;> rfl
  exact readList_i32_wire (reader := footerReader) (header := [37])
    (.short rfl rfl (by decide)) encodingWire (by decide) at_

/-- The eight payload spans of y's ColumnMetaData. Field ID 8 is absent. -/
@[expose] def yMetadataSpans : List Traversal.Field :=
  [⟨1, .payload .i32, 49, 50⟩, ⟨2, .payload .list, 51, 54⟩, ⟨3, .payload .list, 55, 58⟩,
   ⟨4, .payload .i32, 59, 60⟩, ⟨5, .payload .i64, 61, 62⟩, ⟨6, .payload .i64, 63, 64⟩,
   ⟨7, .payload .i64, 65, 66⟩, ⟨9, .payload .i64, 67, 68⟩]

private theorem shortInt {depth : Nat} (previous id : Int) (width : Width) (value : Int)
    (header byte : UInt8) (delta : Nat)
    (ok : header.toNat = 16 * delta + (Value.int width value).tag ∧ 0 < delta ∧
      id = previous + delta ∧ (-32768 ≤ id ∧ id < 32768) ∧ byte.toNat = zigzag value ∧
      zigzag value < 128 ∧ -width.halfRange ≤ value ∧ value < width.halfRange) :
    FieldWire .canonical footerReader.limits depth previous id [header] [byte] (Value.int width value).fieldType := by
  obtain ⟨tag, pos, next, idRange, code, small, range⟩ := ok
  exact .value (FieldHeaderWire.single tag pos (by cases width <;> simp [Value.tag]) next idRange)
    (.int width (VarintWire.single code small) (by cases width <;> simp [Width.byteCount, Width.bits]) range)
    (by simp [Value.Fits])

private theorem yEncodings (depth : Nat) :
    FieldWire .canonical footerReader.limits (depth + 1) 1 2 [25] [37, 0, 6] (.payload .list) := by
  refine .list (listHeader := [37]) (body := [0, 6]) (type := .i32) (xs := [.int .i32 0, .int .i32 3])
    (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
    (.short rfl rfl (by decide)) ?_ (by decide) (by simp [Value.fieldType, Value.Fits])
  exact ItemsWire.map (Value.int .i32) encodingWire

private theorem yPath (depth : Nat) :
    FieldWire .canonical footerReader.limits (depth + 1) 2 3 [25] [24, 1, 121] (.payload .list) := by
  refine .list (listHeader := [24]) (body := [1, 121]) (type := .binary) (xs := [.binary [121]])
    (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
    (.short rfl rfl (by decide)) ?_ (by decide) (by simp [Value.fieldType, Value.Fits, footerReader])
  refine .cons (bytes := [1, 121]) ?_ .nil
  exact .binary (lengthBytes := [1]) (.last 1 (by decide)) (by decide) (by decide)

/-- Exact source bytes, with one level available for the two list fields. -/
theorem yMetadataWire (depth : Nat) :
    IndexedFieldsWire .canonical footerReader.limits (depth + 1) 0 48
      ((footerBytes.drop 48).take 21) yMetadataSpans := by
  refine .field (shortInt 0 1 .i32 1 21 2 1 (by decide)) ?_
  refine .field (yEncodings depth) (.field (yPath depth) ?_)
  refine .field (shortInt 3 4 .i32 0 21 0 1 (by decide)) ?_
  refine .field (shortInt 4 5 .i64 2 22 4 1 (by decide)) ?_
  refine .field (shortInt 5 6 .i64 27 22 54 1 (by decide)) ?_
  refine .field (shortInt 6 7 .i64 27 22 54 1 (by decide)) ?_
  exact .field (shortInt 7 9 .i64 52 38 104 2 (by decide)) .stop

/-- Both traversals consume the metadata STOP at 68 and leave the
enclosing ColumnChunk STOP at 69 untouched. -/
theorem yMetadataStruct :
    Traversal.readStruct footerReader 48 = .ok (yMetadataSpans, 69) ∧
    ∀ depth, skipField footerReader (depth + 2) (.payload .struct) 48 = .ok ((), 69) := by
  have pos : footerReader.source.toList.drop 48 = (footerBytes.drop 48).take 21 ++ footerBytes.drop 69 := by
    rw [slice]
    rfl
  exact ⟨readStruct_indexed (reader := footerReader) rfl (yMetadataWire 30) (by decide) pos,
    fun depth => skipStruct_indexed (reader := footerReader) (yMetadataWire depth) (by decide) pos⟩

/-- Field 9 is the eighth entry and exceeds a budget of seven fields. -/
theorem yMetadataFieldLimit :
    (Traversal.readStruct { footerReader with limits.maxStructFields := 7 } 48).map Prod.snd =
      .error .fieldLimit := by decide +kernel

end Silmaril.Formats.Parquet.FlatColumn.Expanded.OrderedInt32.Examples
