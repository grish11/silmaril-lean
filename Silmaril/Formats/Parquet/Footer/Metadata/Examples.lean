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

private def schemaValues : List Value :=
  [.struct schemaRoot, .struct (schemaLeaf true 121),
   .struct (schemaLeaf false 120), .struct (schemaLeaf true 122)]

private theorem schemaItems :
    ItemsWire (PayloadWire .canonical) ((footerBytes.drop 4).take 35) schemaValues :=
  .cons (PayloadWire.struct rootWire) (.cons (PayloadWire.struct (leafWire true 121))
    (.cons (PayloadWire.struct (leafWire false 120)) (.cons (PayloadWire.struct (leafWire true 122)) .nil)))

private theorem schemaFits (d : Nat) :
    ∀ v ∈ schemaValues, v.fieldType = .payload .struct ∧ Value.Fits footerReader.limits (d + 1) v := by
  simp [schemaValues, schemaRoot, schemaLeaf, Value.fieldType, Value.Fits, FieldsFit, footerReader]

/-- Field 2 of FileMetaData contains the root, optional y, required x and
optional z. The cursor stops just before the file row count. -/
theorem schemaList :
    skipField footerReader (footerReader.limits.maxDepth - 1) (.payload .list) 3 = .ok ((), 39) := by
  let payload := (footerBytes.drop 4).take 35
  have at_ : footerReader.source.toList.drop 3 = [76] ++ payload ++ footerBytes.drop 39 := by
    rw [slice]
    rfl
  exact skipList_wire (reader := footerReader) (type := .struct) (depth := 30)
    (.short rfl rfl (by decide)) schemaItems (by decide) (schemaFits 29) at_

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

private theorem encodings (depth : Nat) :
    FieldWire .canonical footerReader.limits (depth + 1) 1 2 [25] [37, 0, 6] (.payload .list) := by
  refine .list (listHeader := [37]) (body := [0, 6]) (type := .i32) (xs := [.int .i32 0, .int .i32 3])
    (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
    (.short rfl rfl (by decide)) ?_ (by decide) (by simp [Value.fieldType, Value.Fits])
  exact ItemsWire.map (Value.int .i32) encodingWire

private theorem singlePath (depth : Nat) (name : UInt8) :
    FieldWire .canonical footerReader.limits (depth + 1) 2 3 [25] [24, 1, name] (.payload .list) := by
  refine .list (listHeader := [24]) (body := [1, name]) (type := .binary) (xs := [.binary [name]])
    (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
    (.short rfl rfl (by simp)) ?_ (by simp [footerReader]) (by simp [Value.fieldType, Value.Fits, footerReader])
  refine .cons (bytes := [1, name]) ?_ .nil
  exact .binary (lengthBytes := [1]) (.last 1 (by decide)) (by decide) (by simp)

private def metadataSpans (s pageWidth : Nat) : List Traversal.Field :=
  [⟨1, .payload .i32, s + 1, s + 2⟩, ⟨2, .payload .list, s + 3, s + 6⟩, ⟨3, .payload .list, s + 7, s + 10⟩,
   ⟨4, .payload .i32, s + 11, s + 12⟩, ⟨5, .payload .i64, s + 13, s + 14⟩, ⟨6, .payload .i64, s + 15, s + 16⟩,
   ⟨7, .payload .i64, s + 17, s + 18⟩, ⟨9, .payload .i64, s + 19, s + 19 + pageWidth⟩]

private theorem metadataWire (d s : Nat) (name : UInt8) {codec raw stored : UInt8} {page : List UInt8}
    (hc : FieldWire .canonical footerReader.limits (d + 1) 3 4 [21] [codec] (.payload .i32))
    (hr : FieldWire .canonical footerReader.limits (d + 1) 5 6 [22] [raw] (.payload .i64))
    (hs : FieldWire .canonical footerReader.limits (d + 1) 6 7 [22] [stored] (.payload .i64))
    (hp : FieldWire .canonical footerReader.limits (d + 1) 7 9 [38] page (.payload .i64)) :
    IndexedFieldsWire .canonical footerReader.limits (d + 1) 0 s
      ([21, 2, 25, 37, 0, 6, 25, 24, 1, name, 21, codec, 22, 4, 22, raw, 22, stored, 38] ++ page ++ [0])
      (metadataSpans s page.length) := by
  refine .field (shortInt 0 1 .i32 1 21 2 1 (by decide)) ?_
  refine .field (encodings d) (.field (singlePath d name) (.field hc ?_))
  refine .field (shortInt 4 5 .i64 2 22 4 1 (by decide)) ?_
  exact .field hr (.field hs (.field hp .stop))

/-- Exact source bytes, with one level available for the two list fields. -/
theorem yMetadataWire (depth : Nat) :
    IndexedFieldsWire .canonical footerReader.limits (depth + 1) 0 48
      ((footerBytes.drop 48).take 21) yMetadataSpans :=
  metadataWire depth 48 121 (shortInt 3 4 .i32 0 21 0 1 (by decide))
    (shortInt 5 6 .i64 27 22 54 1 (by decide)) (shortInt 6 7 .i64 27 22 54 1 (by decide))
    (shortInt 7 9 .i64 52 38 104 2 (by decide))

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

private theorem xMetadataWire (d : Nat) :
    IndexedFieldsWire .canonical footerReader.limits (d + 1) 0 73
      ((footerBytes.drop 73).take 21) (metadataSpans 73 1) :=
  metadataWire d 73 120 (shortInt 3 4 .i32 2 21 4 1 (by decide))
    (shortInt 5 6 .i64 30 22 60 1 (by decide)) (shortInt 6 7 .i64 48 22 96 1 (by decide))
    (shortInt 7 9 .i64 4 38 8 2 (by decide))

private theorem zMetadataWire (d : Nat) :
    IndexedFieldsWire .canonical footerReader.limits (d + 1) 0 98
      ((footerBytes.drop 98).take 22) (metadataSpans 98 2) := by
  have page : FieldWire .canonical footerReader.limits (d + 1) 7 9 [38] [158, 1] (.payload .i64) :=
    .value (v := .int .i64 79) (FieldHeaderWire.single (delta := 2) rfl (by decide) (by decide) rfl (by decide))
      (.int .i64 (.more 158 (by decide) (.last 1 (by decide)) (by decide)) (by decide) (by decide))
      (by simp [Value.Fits])
  exact metadataWire d 98 122 (shortInt 3 4 .i32 0 21 0 1 (by decide))
    (shortInt 5 6 .i64 27 22 54 1 (by decide)) (shortInt 6 7 .i64 27 22 54 1 (by decide)) page

/-- The metadata payload contains its own STOP but excludes the chunk's STOP. -/
@[expose] def chunkSpans (start metadataEnd : Nat) : List Traversal.Field :=
  [⟨2, .payload .i64, start + 1, start + 2⟩, ⟨3, .payload .struct, start + 3, metadataEnd⟩]

private theorem chunkWire (start : Nat) {d : Nat} {bytes : List UInt8} {spans : List Traversal.Field}
    (inner : IndexedFieldsWire .canonical footerReader.limits d 0 (start + 3) bytes spans)
    (count : spans.length ≤ footerReader.limits.maxStructFields) :
    IndexedFieldsWire .canonical footerReader.limits (d + 1) 0 start ([38, 0, 28] ++ bytes ++ [0])
      (chunkSpans start (start + 3 + bytes.length)) :=
  .field (shortInt 0 2 .i64 0 38 0 2 (by decide))
    (.cons (.struct (header := [28])
      (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide)) inner count) .stop)

theorem yChunkWire (d : Nat) :
    IndexedFieldsWire .canonical footerReader.limits (d + 2) 0 45
      ((footerBytes.drop 45).take 25) (chunkSpans 45 69) :=
  chunkWire 45 (yMetadataWire d) (by decide)

/-- The outer STOP at 69 is consumed, leaving the start of x's chunk at 70. -/
theorem yChunkStruct :
    Traversal.readStruct footerReader 45 = .ok (chunkSpans 45 69, 70) :=
  readStruct_indexed (reader := footerReader) (suffix := footerBytes.drop 70)
    rfl (yChunkWire 29) (by decide) (by rw [slice]; rfl)

/-- The column chunks in footer order, each with its own nested metadata. -/
theorem columnChunksWire (d : Nat) :
    IndexedStructsWire .canonical footerReader.limits (d + 3) 45 ((footerBytes.drop 45).take 76)
      [chunkSpans 45 69, chunkSpans 70 94, chunkSpans 95 120] :=
  .cons (yChunkWire d) (by decide)
    (.cons (chunkWire 70 (xMetadataWire d) (by decide)) (by decide)
      (.cons (chunkWire 95 (zMetadataWire d) (by decide)) (by decide) .nil))

@[expose] def groupSpans : List Traversal.Field :=
  [⟨1, .payload .list, 44, 121⟩, ⟨2, .payload .i64, 122, 124⟩, ⟨3, .payload .i64, 125, 126⟩]

theorem rowGroupWire (d : Nat) :
    IndexedFieldsWire .canonical footerReader.limits (d + 4) 0 43
      ((footerBytes.drop 43).take 84) groupSpans := by
  refine .cons (.structList (header := [25]) (listHeader := [60])
    (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
    (.short rfl rfl (by decide)) (columnChunksWire d) (by decide)) ?_
  refine .field (.value (v := .int .i64 84) (header := [22]) (payload := [168, 1])
    (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
    (.int .i64 (.more 168 (by decide) (.last 1 (by decide)) (by decide)) (by decide) (by decide))
    (by simp [Value.Fits])) ?_
  exact .field (shortInt 2 3 .i64 2 22 4 1 (by decide)) .stop

/-- The row group ends just before FileMetaData's STOP. -/
theorem rowGroupStruct :
    Traversal.readStruct footerReader 43 = .ok (groupSpans, 127) ∧
    skipField footerReader 5 (.payload .struct) 43 = .ok ((), 127) := by
  have pos : footerReader.source.toList.drop 43 = (footerBytes.drop 43).take 84 ++ [0] := by
    rw [slice]
    rfl
  exact ⟨readStruct_indexed (reader := footerReader) rfl (rowGroupWire 27) (by decide) pos,
    skipStruct_indexed (reader := footerReader) (rowGroupWire 0) (by decide) pos⟩

@[expose] def footerSpans : List Traversal.Field :=
  [⟨1, .payload .i32, 1, 2⟩, ⟨2, .payload .list, 3, 39⟩,
   ⟨3, .payload .i64, 40, 41⟩, ⟨4, .payload .list, 42, 127⟩]

/-- The schema and row-group lists occupy separate fields. The longest
branch needs six further levels below the enclosing FileMetaData struct. -/
theorem footerFieldsWire (d : Nat) :
    IndexedFieldsWire .canonical footerReader.limits (d + 6) 0 0 footerBytes footerSpans := by
  refine .field (shortInt 0 1 .i32 2 21 4 1 (by decide)) ?_
  refine .field (.list (header := [25]) (listHeader := [76]) (type := .struct)
    (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
    (.short rfl rfl (by decide)) schemaItems (by decide) (schemaFits (d + 4))) ?_
  refine .field (shortInt 2 3 .i64 2 22 4 1 (by decide)) ?_
  exact .cons (.structList (header := [25]) (listHeader := [28])
    (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
    (.short rfl rfl (by decide)) (.cons (rowGroupWire d) (by decide) .nil) (by decide)) .stop

/-- Structural indexing of this footer consumes the final STOP at 127. -/
theorem footerStruct :
    Traversal.readStruct footerReader 0 = .ok (footerSpans, 128) ∧
    skipField footerReader 7 (.payload .struct) 0 = .ok ((), 128) := by
  have pos : footerReader.source.toList.drop 0 = footerBytes ++ [] := by simp [slice]
  have len : 0 + footerBytes.length = 128 := by decide +kernel
  rw [← len]
  exact ⟨readStruct_indexed (reader := footerReader) rfl (footerFieldsWire 25) (by decide) pos,
    skipStruct_indexed (reader := footerReader) (footerFieldsWire 0) (by decide) pos⟩

/-- Six levels allow the nested column metadata but leave no depth for its lists. -/
theorem footerDepthLimit :
    (Traversal.readStruct { footerReader with limits.maxDepth := 6 } 0).map Prod.snd =
      .error .depthLimit := by decide +kernel

end Silmaril.Formats.Parquet.FlatColumn.Expanded.OrderedInt32.Examples
