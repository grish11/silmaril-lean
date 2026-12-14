module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable.Examples
public import Silmaril.Formats.ThriftCompact.Wire.Collection.Thms
import Silmaril.Formats.ThriftCompact.Wire.Thms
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
