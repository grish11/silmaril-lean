module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable.Examples
public import Silmaril.Formats.ThriftCompact.Wire.Collection.Thms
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

end Silmaril.Formats.Parquet.FlatColumn.Expanded.OrderedInt32.Examples
