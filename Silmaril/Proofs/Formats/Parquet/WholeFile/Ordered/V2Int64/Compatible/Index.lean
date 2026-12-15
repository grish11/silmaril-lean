module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Compatible.ExampleBytes
import all Silmaril.Formats.Parquet.Footer.Metadata.Examples
import all Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Footer

/-! Absolute field spans relative to the writer's footer. The statistics
and column order each consume their complete nested Compact payload. -/

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Compatible.Fixture

open Silmaril.Formats Silmaril.Formats.Parquet ThriftCompact ThriftCompact.Wire Footer.Wire
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Compatible.Examples
open FlatColumn.Expanded.OrderedInt32.Examples (shortInt singlePath chunkSpans chunkWire)

def reader : Traversal.Reader := ⟨.ofList footer, {}, .canonical⟩

def rootSpans : List Traversal.Field :=
  [⟨3, .payload .i32, 5, 6⟩, ⟨4, .payload .binary, 7, 14⟩, ⟨5, .payload .i32, 15, 16⟩]
def leafSpans : List Traversal.Field :=
  [⟨1, .payload .i32, 18, 19⟩, ⟨3, .payload .i32, 20, 21⟩, ⟨4, .payload .binary, 22, 24⟩]
def columnSpans : List Traversal.Field :=
  [⟨1, .payload .i32, 35, 36⟩, ⟨2, .payload .list, 37, 40⟩, ⟨3, .payload .list, 41, 44⟩,
   ⟨4, .payload .i32, 45, 46⟩, ⟨5, .payload .i64, 47, 48⟩, ⟨6, .payload .i64, 49, 50⟩,
   ⟨7, .payload .i64, 51, 52⟩, ⟨9, .payload .i64, 53, 54⟩, ⟨13, .payload .list, 55, 63⟩,
   ⟨16, .payload .struct, 64, 71⟩]
def groupSpans : List Traversal.Field :=
  [⟨1, .payload .list, 30, 73⟩, ⟨2, .payload .i64, 74, 75⟩, ⟨3, .payload .i64, 76, 77⟩,
   ⟨5, .payload .i64, 78, 79⟩, ⟨6, .payload .i64, 80, 81⟩]
def fileSpans : List Traversal.Field :=
  [⟨1, .payload .i32, 1, 2⟩, ⟨2, .payload .list, 3, 25⟩, ⟨3, .payload .i64, 26, 27⟩,
   ⟨4, .payload .list, 28, 82⟩, ⟨6, .payload .binary, 83, 116⟩, ⟨7, .payload .list, 117, 121⟩]

private theorem binary {d : Nat} {prev id : Int} {head : UInt8}
    (h : FieldHeaderWire .canonical prev [head] id 8) (n : UInt8) (bs : List UInt8)
    (eq : n.toNat = bs.length) (short : bs.length < 128) :
    FieldWire .canonical reader.limits d prev id [head] (n :: bs) (.payload .binary) := by
  refine .value (v := .binary bs) h (.binary (lengthBytes := [n]) (VarintWire.single eq short)
    (by simp) (by omega)) ?_
  change bs.length ≤ reader.limits.maxBinaryBytes
  exact Nat.le_trans (Nat.le_of_lt short) (by decide)

theorem rootIndex (d : Nat) :
    IndexedFieldsWire .canonical reader.limits d 0 4
      [53, 0, 24, 6, 115, 99, 104, 101, 109, 97, 21, 2, 0] rootSpans :=
  .field (shortInt 0 3 .i32 0 53 0 3 (by decide)) <|
    .field (binary (head := 24) (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
      6 [115, 99, 104, 101, 109, 97] rfl (by decide)) <| .field (shortInt 4 5 .i32 1 21 2 1 (by decide)) .stop

theorem schemaIndex (d : Nat) :
    IndexedStructsWire .canonical reader.limits (d + 1) 4 ((footer.drop 4).take 21) [rootSpans, leafSpans] := by
  refine .cons (bytes := [53, 0, 24, 6, 115, 99, 104, 101, 109, 97, 21, 2, 0]) ?_ (by decide)
    (.cons (bytes := [21, 4, 37, 2, 24, 1, 110, 0]) ?_ (by decide) .nil)
  · exact rootIndex d
  · exact .field (shortInt 0 1 .i32 2 21 4 1 (by decide)) <| .field (shortInt 1 3 .i32 1 37 2 2 (by decide)) <|
      .field (binary (head := 24) (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
        1 [110] rfl (by decide)) .stop

private theorem encodingStats (d : Nat) :
    IndexedStructsWire .canonical reader.limits (d + 1) 56 [21, 0, 21, 10, 21, 2, 0]
      [[⟨1, .payload .i32, 57, 58⟩, ⟨2, .payload .i32, 59, 60⟩, ⟨3, .payload .i32, 61, 62⟩]] :=
  .cons (bytes := [21, 0, 21, 10, 21, 2, 0])
    (.field (shortInt 0 1 .i32 0 21 0 1 (by decide)) <| .field (shortInt 1 2 .i32 5 21 10 1 (by decide)) <|
      .field (shortInt 2 3 .i32 1 21 2 1 (by decide)) .stop) (by decide) .nil

private theorem sizeStats (d : Nat) :
    IndexedFieldsWire .canonical reader.limits (d + 1) 0 64 [41, 6, 25, 38, 4, 8, 0]
      [⟨2, .payload .list, 65, 66⟩, ⟨3, .payload .list, 67, 70⟩] := by
  refine .field (.list (header := [41]) (listHeader := [6]) (body := []) (type := .i64) (xs := [])
    (FieldHeaderWire.single (delta := 2) rfl (by decide) (by decide) rfl (by decide))
    (.short rfl rfl (by decide)) .nil (by decide) (by simp)) ?_
  refine .field (.list (header := [25]) (listHeader := [38]) (body := [4, 8]) (type := .i64)
    (xs := [.int .i64 2, .int .i64 4])
    (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
    (.short rfl rfl (by decide)) ?_ (by decide) (by simp [Value.fieldType, Value.Fits])) .stop
  refine .cons (bytes := [4]) ?_ (.cons (bytes := [8]) ?_ .nil)
  all_goals exact .int _ (VarintWire.single (by decide) (by decide)) (by decide) (by decide)

theorem columnIndex (d : Nat) :
    IndexedFieldsWire .canonical reader.limits (d + 2) 0 34 columnBytes columnSpans := by
  refine .field (shortInt 0 1 .i32 2 21 4 1 (by decide)) <|
    .field (V2Int64.Fixture.encodings (d + 1)) <| .field (singlePath (d + 1) 110) <|
    .field (shortInt 3 4 .i32 0 21 0 1 (by decide)) <| .field (shortInt 4 5 .i64 6 22 12 1 (by decide)) <|
    .field (shortInt 5 6 .i64 48 22 96 1 (by decide)) <| .field (shortInt 6 7 .i64 48 22 96 1 (by decide)) <|
    .field (shortInt 7 9 .i64 4 38 8 2 (by decide)) ?_
  refine .cons (.structList (header := [73]) (listHeader := [28])
    (FieldHeaderWire.single (delta := 4) rfl (by decide) (by decide) rfl (by decide))
    (.short rfl rfl (by decide)) (encodingStats d) (by decide)) ?_
  exact .cons (.struct (header := [60])
    (FieldHeaderWire.single (delta := 3) rfl (by decide) (by decide) rfl (by decide))
    (sizeStats d) (by decide)) .stop

theorem chunksIndex (d : Nat) :
    IndexedStructsWire .canonical reader.limits (d + 4) 31 ([38, 0, 28] ++ columnBytes ++ [0])
      [chunkSpans 31 72] :=
  .cons (bytes := [38, 0, 28] ++ columnBytes ++ [0])
    (chunkWire 31 (columnIndex d) (by decide)) (by decide) .nil

theorem groupsIndex (d : Nat) :
    IndexedStructsWire .canonical reader.limits (d + 6) 29 groupBytes [groupSpans] := by
  refine .cons (bytes := groupBytes) ?_ (by decide) .nil
  refine .cons (.structList (header := [25]) (listHeader := [28])
    (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
    (.short rfl rfl (by decide)) (chunksIndex d) (by decide)) ?_
  exact .field (shortInt 1 2 .i64 48 22 96 1 (by decide)) <|
    .field (shortInt 2 3 .i64 6 22 12 1 (by decide)) <|
    .field (shortInt 3 5 .i64 4 38 8 2 (by decide)) <| .field (shortInt 5 6 .i64 48 22 96 1 (by decide)) .stop

private theorem orders :
    IndexedStructsWire .canonical reader.limits 30 118 [28, 0, 0] [[⟨1, .payload .struct, 119, 120⟩]] :=
  .cons (bytes := [28, 0, 0]) (.cons (.struct (header := [28])
    (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
    .stop (by decide)) .stop) (by decide) .nil

theorem fileIndex : IndexedFieldsWire .canonical reader.limits 31 0 0 footer fileSpans := by
  refine .field (shortInt 0 1 .i32 2 21 4 1 (by decide)) ?_
  refine .cons (.structList (header := [25]) (listHeader := [44])
    (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
    (.short rfl rfl (by decide)) (schemaIndex 29) (by decide)) ?_
  refine .field (shortInt 2 3 .i64 6 22 12 1 (by decide)) ?_
  refine .cons (.structList (header := [25]) (listHeader := [28])
    (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
    (.short rfl rfl (by decide)) (groupsIndex 24) (by decide)) ?_
  refine .field (binary (head := 40) (FieldHeaderWire.single (delta := 2) rfl (by decide) (by decide) rfl (by decide))
    32 creatorBytes rfl (by decide)) ?_
  exact .cons (.structList (header := [25]) (listHeader := [28])
    (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
    (.short rfl rfl (by decide)) orders (by decide)) .stop

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Compatible.Fixture
