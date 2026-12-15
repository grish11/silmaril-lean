module

public import Silmaril.Formats.Parquet.MapFile.V2Plain.ExampleBytes
import Silmaril.Formats.ThriftCompact.Wire.Thms
import all Silmaril.Formats.Parquet.Footer.ColumnOrder.Defs
import all Silmaril.Formats.Parquet.ListFile.Defs

/-! Footer-relative field spans through STOP. Skipped order and statistics
payloads are accounted for in the outer Compact traversal. -/

namespace Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.Fixture

open Silmaril.Formats Parquet ThriftCompact ThriftCompact.Wire Footer.Wire
open MapFile.V2Plain MapFile.V2Plain.Examples

set_option maxRecDepth 4096

private def reader : Traversal.Reader := ⟨.ofList footer, {}, .canonical⟩

private def sectionBytes (a b : Nat) := (footer.drop a).take (b - a)

private theorem head {p id : Int} {b : UInt8} {tag : Nat} (delta : Nat)
    (ok : b.toNat = 16 * delta + tag ∧ 0 < delta ∧ tag < 16 ∧ id = p + delta ∧ -32768 ≤ id ∧ id < 32768) :
    FieldHeaderWire .canonical p [b] id tag :=
  FieldHeaderWire.single ok.1 ok.2.1 ok.2.2.1 ok.2.2.2.1 ok.2.2.2.2

private theorem shortInt {d : Nat} (p id : Int) (w : Width) (n : Int) (h b : UInt8) (delta : Nat)
    (ok : (h.toNat = 16 * delta + (Value.int w n).tag ∧ 0 < delta ∧ (Value.int w n).tag < 16 ∧
      id = p + delta ∧ -32768 ≤ id ∧ id < 32768) ∧ b.toNat = zigzag n ∧ zigzag n < 128 ∧
      -w.halfRange ≤ n ∧ n < w.halfRange) :
    FieldWire .canonical reader.limits d p id [h] [b] (Value.int w n).fieldType := by
  refine .value (head delta ok.1) (.int w (VarintWire.single ok.2.1 ok.2.2.1) ?_ ok.2.2.2) ?_
  · cases w <;> simp [Width.byteCount, Width.bits]
  · simp [Value.Fits]

private theorem binary {d : Nat} {prev id : Int} {head : UInt8}
    (h : FieldHeaderWire .canonical prev [head] id 8) (n : UInt8) (bs : List UInt8)
    (eq : n.toNat = bs.length) (short : bs.length < 128) :
    FieldWire .canonical reader.limits d prev id [head] (n :: bs) (.payload .binary) := by
  refine .value (v := .binary bs) h (.binary (lengthBytes := [n]) (VarintWire.single eq short)
    (by simp) (by omega)) ?_
  change bs.length ≤ reader.limits.maxBinaryBytes
  exact Nat.le_trans (Nat.le_of_lt short) (by decide)

private theorem slice : reader.source.toList = footer := by simp [reader]

private theorem atSpan {α : Type} {spans : List Traversal.Field} {id : Int} {type : ValueType}
    {wire : List UInt8 → α → Prop} {value : α} (s : Nat) (bytes : List UInt8)
    (pos : spans.filter (·.id == id) = [⟨id, .payload type, s, s + bytes.length⟩])
    (data : footer.drop s = bytes ++ footer.drop (s + bytes.length))
    (body : wire bytes value) : FieldAt reader spans id type wire value :=
  ⟨s, bytes, _, pos, by rw [slice]; exact data, body⟩

private theorem text {s : String} {len : UInt8} {bs : List UInt8}
    (eq : (Bytes.mk s.toUTF8).toList = bs) (n : len.toNat = bs.length) (small : bs.length < 128) :
    TextWire reader (len :: bs) s := by
  simp only [TextWire, eq]
  exact ⟨.binary (lengthBytes := [len]) (VarintWire.single n small) (by simp) (by omega),
    Nat.le_trans (Nat.le_of_lt small) (by decide)⟩

private theorem total : IntWire reader .i64 [172, 1] 86 :=
  .int _ (.more 172 (by decide) (.last 1 (by decide)) (by decide)) (by decide) (by decide)

private theorem codesWire :
    ItemsWire (PayloadWire .canonical) [6, 0]
      [.int .i32 3, .int .i32 0] := by
  refine .cons (bytes := [6]) (.int _ (.last 6 (by decide)) (by decide) (by decide)) ?_
  refine .cons (bytes := [0]) (.int _ (.last 0 (by decide)) (by decide) (by decide)) ?_
  exact .nil

private theorem keyPathWire :
    ItemsWire (PayloadWire .canonical) [1, 109, 9, 107, 101, 121, 95, 118, 97, 108, 117, 101, 3, 107, 101, 121]
      [.binary [109], .binary [107, 101, 121, 95, 118, 97, 108, 117, 101], .binary [107, 101, 121]] := by
  refine .cons (bytes := [1, 109]) (.binary (lengthBytes := [1])
    (VarintWire.single rfl (by decide)) (by decide) (by decide)) ?_
  refine .cons (bytes := [9, 107, 101, 121, 95, 118, 97, 108, 117, 101]) (.binary (lengthBytes := [9])
    (VarintWire.single rfl (by decide)) (by decide) (by decide)) ?_
  refine .cons (bytes := [3, 107, 101, 121]) (.binary (lengthBytes := [3])
    (VarintWire.single rfl (by decide)) (by decide) (by decide)) ?_
  exact .nil

private theorem valuePathWire :
    ItemsWire (PayloadWire .canonical) [1, 109, 9, 107, 101, 121, 95, 118, 97, 108, 117, 101, 5, 118, 97, 108, 117, 101]
      [.binary [109], .binary [107, 101, 121, 95, 118, 97, 108, 117, 101], .binary [118, 97, 108, 117, 101]] := by
  refine .cons (bytes := [1, 109]) (.binary (lengthBytes := [1])
    (VarintWire.single rfl (by decide)) (by decide) (by decide)) ?_
  refine .cons (bytes := [9, 107, 101, 121, 95, 118, 97, 108, 117, 101]) (.binary (lengthBytes := [9])
    (VarintWire.single rfl (by decide)) (by decide) (by decide)) ?_
  refine .cons (bytes := [5, 118, 97, 108, 117, 101]) (.binary (lengthBytes := [5])
    (VarintWire.single rfl (by decide)) (by decide) (by decide)) ?_
  exact .nil

private theorem repsWire :
    ItemsWire (PayloadWire .canonical) [10, 4]
      [.int .i64 5, .int .i64 2] := by
  refine .cons (bytes := [10]) (.int _ (.last 10 (by decide)) (by decide) (by decide)) ?_
  refine .cons (bytes := [4]) (.int _ (.last 4 (by decide)) (by decide) (by decide)) ?_
  exact .nil

private theorem keyDefsWire :
    ItemsWire (PayloadWire .canonical) [2, 2, 10]
      [.int .i64 1, .int .i64 1, .int .i64 5] := by
  refine .cons (bytes := [2]) (.int _ (.last 2 (by decide)) (by decide) (by decide)) ?_
  refine .cons (bytes := [2]) (.int _ (.last 2 (by decide)) (by decide) (by decide)) ?_
  refine .cons (bytes := [10]) (.int _ (.last 10 (by decide)) (by decide) (by decide)) ?_
  exact .nil

private theorem valueDefsWire :
    ItemsWire (PayloadWire .canonical) [2, 2, 6, 4]
      [.int .i64 1, .int .i64 1, .int .i64 3, .int .i64 2] := by
  refine .cons (bytes := [2]) (.int _ (.last 2 (by decide)) (by decide) (by decide)) ?_
  refine .cons (bytes := [2]) (.int _ (.last 2 (by decide)) (by decide) (by decide)) ?_
  refine .cons (bytes := [6]) (.int _ (.last 6 (by decide)) (by decide) (by decide)) ?_
  refine .cons (bytes := [4]) (.int _ (.last 4 (by decide)) (by decide) (by decide)) ?_
  exact .nil

private def emptyMapFields : List Traversal.Field :=
  []

private theorem emptyMapIndex (d : Nat) :
    IndexedFieldsWire .canonical reader.limits (d + 0) 0 28 (sectionBytes 28 29) emptyMapFields := by
  exact .stop

private def logicalFields : List Traversal.Field :=
  [⟨2, .payload .struct, 28, 29⟩]

private theorem logicalIndex (d : Nat) :
    IndexedFieldsWire .canonical reader.limits (d + 1) 0 27 (sectionBytes 27 30) logicalFields := by
  refine .cons (.struct (header := [44]) (head 2 (by decide)) (emptyMapIndex d) (by decide)) ?_
  exact .stop

private def rootFields : List Traversal.Field :=
  [⟨3, .payload .i32, 5, 6⟩, ⟨4, .payload .binary, 7, 14⟩, ⟨5, .payload .i32, 15, 16⟩]

private theorem rootIndex (d : Nat) :
    IndexedFieldsWire .canonical reader.limits (d + 0) 0 4 (sectionBytes 4 17) rootFields := by
  refine .field (shortInt 0 3 .i32 0 53 0 3 (by decide)) ?_
  refine .field (binary (head := 24) (head 1 (by decide)) 6 [115, 99, 104, 101, 109, 97] rfl (by decide)) ?_
  refine .field (shortInt 4 5 .i32 1 21 2 1 (by decide)) ?_
  exact .stop

private def outerFields : List Traversal.Field :=
  [⟨3, .payload .i32, 18, 19⟩, ⟨4, .payload .binary, 20, 22⟩, ⟨5, .payload .i32, 23, 24⟩,
   ⟨6, .payload .i32, 25, 26⟩, ⟨10, .payload .struct, 27, 30⟩]

private theorem outerIndex (d : Nat) :
    IndexedFieldsWire .canonical reader.limits (d + 2) 0 17 (sectionBytes 17 31) outerFields := by
  refine .field (shortInt 0 3 .i32 1 53 2 3 (by decide)) ?_
  refine .field (binary (head := 24) (head 1 (by decide)) 1 [109] rfl (by decide)) ?_
  refine .field (shortInt 4 5 .i32 1 21 2 1 (by decide)) ?_
  refine .field (shortInt 5 6 .i32 1 21 2 1 (by decide)) ?_
  refine .cons (.struct (header := [76]) (head 4 (by decide)) (logicalIndex d) (by decide)) ?_
  exact .stop

private def wrapperFields : List Traversal.Field :=
  [⟨3, .payload .i32, 32, 33⟩, ⟨4, .payload .binary, 34, 44⟩, ⟨5, .payload .i32, 45, 46⟩]

private theorem wrapperIndex (d : Nat) :
    IndexedFieldsWire .canonical reader.limits (d + 0) 0 31 (sectionBytes 31 47) wrapperFields := by
  refine .field (shortInt 0 3 .i32 2 53 4 3 (by decide)) ?_
  refine .field (binary (head := 24) (head 1 (by decide)) 9 [107, 101, 121, 95, 118, 97, 108, 117, 101] rfl (by decide)) ?_
  refine .field (shortInt 4 5 .i32 2 21 4 1 (by decide)) ?_
  exact .stop

private def keyFields : List Traversal.Field :=
  [⟨1, .payload .i32, 48, 49⟩, ⟨3, .payload .i32, 50, 51⟩, ⟨4, .payload .binary, 52, 56⟩]

private theorem keyIndex (d : Nat) :
    IndexedFieldsWire .canonical reader.limits (d + 0) 0 47 (sectionBytes 47 57) keyFields := by
  refine .field (shortInt 0 1 .i32 1 21 2 1 (by decide)) ?_
  refine .field (shortInt 1 3 .i32 0 37 0 2 (by decide)) ?_
  refine .field (binary (head := 24) (head 1 (by decide)) 3 [107, 101, 121] rfl (by decide)) ?_
  exact .stop

private def valueFields : List Traversal.Field :=
  [⟨1, .payload .i32, 58, 59⟩, ⟨3, .payload .i32, 60, 61⟩, ⟨4, .payload .binary, 62, 68⟩]

private theorem valueIndex (d : Nat) :
    IndexedFieldsWire .canonical reader.limits (d + 0) 0 57 (sectionBytes 57 69) valueFields := by
  refine .field (shortInt 0 1 .i32 1 21 2 1 (by decide)) ?_
  refine .field (shortInt 1 3 .i32 1 37 2 2 (by decide)) ?_
  refine .field (binary (head := 24) (head 1 (by decide)) 5 [118, 97, 108, 117, 101] rfl (by decide)) ?_
  exact .stop

private def keyStatsFields : List Traversal.Field :=
  [⟨1, .payload .i32, 115, 116⟩, ⟨2, .payload .i32, 117, 118⟩, ⟨3, .payload .i32, 119, 120⟩]

private theorem keyStatsIndex (d : Nat) :
    IndexedFieldsWire .canonical reader.limits (d + 0) 0 114 (sectionBytes 114 121) keyStatsFields := by
  refine .field (shortInt 0 1 .i32 0 21 0 1 (by decide)) ?_
  refine .field (shortInt 1 2 .i32 0 21 0 1 (by decide)) ?_
  refine .field (shortInt 2 3 .i32 1 21 2 1 (by decide)) ?_
  exact .stop

private def keySizesFields : List Traversal.Field :=
  [⟨2, .payload .list, 123, 126⟩, ⟨3, .payload .list, 127, 131⟩]

private theorem keySizesIndex (d : Nat) :
    IndexedFieldsWire .canonical reader.limits (d + 1) 0 122 (sectionBytes 122 132) keySizesFields := by
  refine .field (.list (header := [41]) (listHeader := [38]) (type := .i64) (head 2 (by decide))
    (.short rfl rfl (by decide)) repsWire (by decide) (by simp [Value.fieldType, Value.Fits])) ?_
  refine .field (.list (header := [25]) (listHeader := [54]) (type := .i64) (head 1 (by decide))
    (.short rfl rfl (by decide)) keyDefsWire (by decide) (by simp [Value.fieldType, Value.Fits])) ?_
  exact .stop

private def keyColumnFields : List Traversal.Field :=
  [⟨1, .payload .i32, 79, 80⟩, ⟨2, .payload .list, 81, 84⟩, ⟨3, .payload .list, 85, 102⟩,
   ⟨4, .payload .i32, 103, 104⟩, ⟨5, .payload .i64, 105, 106⟩, ⟨6, .payload .i64, 107, 108⟩,
   ⟨7, .payload .i64, 109, 110⟩, ⟨9, .payload .i64, 111, 112⟩, ⟨13, .payload .list, 113, 121⟩,
   ⟨16, .payload .struct, 122, 132⟩]

private theorem keyColumnIndex (d : Nat) :
    IndexedFieldsWire .canonical reader.limits (d + 2) 0 78 (sectionBytes 78 133) keyColumnFields := by
  refine .field (shortInt 0 1 .i32 1 21 2 1 (by decide)) ?_
  refine .field (.list (header := [25]) (listHeader := [37]) (type := .i32) (head 1 (by decide))
    (.short rfl rfl (by decide)) codesWire (by decide) (by simp [Value.fieldType, Value.Fits])) ?_
  refine .field (.list (header := [25]) (listHeader := [56]) (type := .binary) (head 1 (by decide))
    (.short rfl rfl (by decide)) keyPathWire (by decide) (by simp [Value.fieldType, Value.Fits]; decide)) ?_
  refine .field (shortInt 3 4 .i32 0 21 0 1 (by decide)) ?_
  refine .field (shortInt 4 5 .i64 7 22 14 1 (by decide)) ?_
  refine .field (shortInt 5 6 .i64 49 22 98 1 (by decide)) ?_
  refine .field (shortInt 6 7 .i64 49 22 98 1 (by decide)) ?_
  refine .field (shortInt 7 9 .i64 4 38 8 2 (by decide)) ?_
  refine .cons (.structList (header := [73]) (listHeader := [28]) (head 4 (by decide))
    (.short rfl rfl (by decide))
    (.cons (bytes := sectionBytes 114 121) (keyStatsIndex d) (by decide)
      .nil) (by decide)) ?_
  refine .cons (.struct (header := [60]) (head 3 (by decide)) (keySizesIndex d) (by decide)) ?_
  exact .stop

private def keyChunkFields : List Traversal.Field :=
  [⟨2, .payload .i64, 76, 77⟩, ⟨3, .payload .struct, 78, 133⟩]

private theorem keyChunkIndex (d : Nat) :
    IndexedFieldsWire .canonical reader.limits (d + 3) 0 75 (sectionBytes 75 134) keyChunkFields := by
  refine .field (shortInt 0 2 .i64 0 38 0 2 (by decide)) ?_
  refine .cons (.struct (header := [28]) (head 1 (by decide)) (keyColumnIndex d) (by decide)) ?_
  exact .stop

private def valueStatsFields : List Traversal.Field :=
  [⟨1, .payload .i32, 176, 177⟩, ⟨2, .payload .i32, 178, 179⟩, ⟨3, .payload .i32, 180, 181⟩]

private theorem valueStatsIndex (d : Nat) :
    IndexedFieldsWire .canonical reader.limits (d + 0) 0 175 (sectionBytes 175 182) valueStatsFields := by
  refine .field (shortInt 0 1 .i32 0 21 0 1 (by decide)) ?_
  refine .field (shortInt 1 2 .i32 0 21 0 1 (by decide)) ?_
  refine .field (shortInt 2 3 .i32 1 21 2 1 (by decide)) ?_
  exact .stop

private def valueSizesFields : List Traversal.Field :=
  [⟨2, .payload .list, 184, 187⟩, ⟨3, .payload .list, 188, 193⟩]

private theorem valueSizesIndex (d : Nat) :
    IndexedFieldsWire .canonical reader.limits (d + 1) 0 183 (sectionBytes 183 194) valueSizesFields := by
  refine .field (.list (header := [41]) (listHeader := [38]) (type := .i64) (head 2 (by decide))
    (.short rfl rfl (by decide)) repsWire (by decide) (by simp [Value.fieldType, Value.Fits])) ?_
  refine .field (.list (header := [25]) (listHeader := [70]) (type := .i64) (head 1 (by decide))
    (.short rfl rfl (by decide)) valueDefsWire (by decide) (by simp [Value.fieldType, Value.Fits])) ?_
  exact .stop

private def valueColumnFields : List Traversal.Field :=
  [⟨1, .payload .i32, 138, 139⟩, ⟨2, .payload .list, 140, 143⟩, ⟨3, .payload .list, 144, 163⟩,
   ⟨4, .payload .i32, 164, 165⟩, ⟨5, .payload .i64, 166, 167⟩, ⟨6, .payload .i64, 168, 169⟩,
   ⟨7, .payload .i64, 170, 171⟩, ⟨9, .payload .i64, 172, 173⟩, ⟨13, .payload .list, 174, 182⟩,
   ⟨16, .payload .struct, 183, 194⟩]

private theorem valueColumnIndex (d : Nat) :
    IndexedFieldsWire .canonical reader.limits (d + 2) 0 137 (sectionBytes 137 195) valueColumnFields := by
  refine .field (shortInt 0 1 .i32 1 21 2 1 (by decide)) ?_
  refine .field (.list (header := [25]) (listHeader := [37]) (type := .i32) (head 1 (by decide))
    (.short rfl rfl (by decide)) codesWire (by decide) (by simp [Value.fieldType, Value.Fits])) ?_
  refine .field (.list (header := [25]) (listHeader := [56]) (type := .binary) (head 1 (by decide))
    (.short rfl rfl (by decide)) valuePathWire (by decide) (by simp [Value.fieldType, Value.Fits]; decide)) ?_
  refine .field (shortInt 3 4 .i32 0 21 0 1 (by decide)) ?_
  refine .field (shortInt 4 5 .i64 7 22 14 1 (by decide)) ?_
  refine .field (shortInt 5 6 .i64 37 22 74 1 (by decide)) ?_
  refine .field (shortInt 6 7 .i64 37 22 74 1 (by decide)) ?_
  refine .field (shortInt 7 9 .i64 53 38 106 2 (by decide)) ?_
  refine .cons (.structList (header := [73]) (listHeader := [28]) (head 4 (by decide))
    (.short rfl rfl (by decide))
    (.cons (bytes := sectionBytes 175 182) (valueStatsIndex d) (by decide)
      .nil) (by decide)) ?_
  refine .cons (.struct (header := [60]) (head 3 (by decide)) (valueSizesIndex d) (by decide)) ?_
  exact .stop

private def valueChunkFields : List Traversal.Field :=
  [⟨2, .payload .i64, 135, 136⟩, ⟨3, .payload .struct, 137, 195⟩]

private theorem valueChunkIndex (d : Nat) :
    IndexedFieldsWire .canonical reader.limits (d + 3) 0 134 (sectionBytes 134 196) valueChunkFields := by
  refine .field (shortInt 0 2 .i64 0 38 0 2 (by decide)) ?_
  refine .cons (.struct (header := [28]) (head 1 (by decide)) (valueColumnIndex d) (by decide)) ?_
  exact .stop

private def groupFields : List Traversal.Field :=
  [⟨1, .payload .list, 74, 196⟩, ⟨2, .payload .i64, 197, 199⟩, ⟨3, .payload .i64, 200, 201⟩,
   ⟨5, .payload .i64, 202, 203⟩, ⟨6, .payload .i64, 204, 206⟩]

private theorem groupIndex (d : Nat) :
    IndexedFieldsWire .canonical reader.limits (d + 5) 0 73 (sectionBytes 73 207) groupFields := by
  refine .cons (.structList (header := [25]) (listHeader := [44]) (head 1 (by decide))
    (.short rfl rfl (by decide))
    (.cons (bytes := sectionBytes 75 134) (keyChunkIndex d) (by decide)
    (.cons (bytes := sectionBytes 134 196) (valueChunkIndex d) (by decide)
      .nil)) (by decide)) ?_
  refine .field (.value (v := .int .i64 86) (header := [22]) (head 1 (by decide)) total (by simp [Value.Fits])) ?_
  refine .field (shortInt 2 3 .i64 5 22 10 1 (by decide)) ?_
  refine .field (shortInt 3 5 .i64 4 38 8 2 (by decide)) ?_
  refine .field (.value (v := .int .i64 86) (header := [22]) (head 1 (by decide)) total (by simp [Value.Fits])) ?_
  exact .stop

private def keyPayloadFields : List Traversal.Field :=
  []

private theorem keyPayloadIndex (d : Nat) :
    IndexedFieldsWire .canonical reader.limits (d + 0) 0 244 (sectionBytes 244 245) keyPayloadFields := by
  exact .stop

private def keyOrderFields : List Traversal.Field :=
  [⟨1, .payload .struct, 244, 245⟩]

private theorem keyOrderIndex (d : Nat) :
    IndexedFieldsWire .canonical reader.limits (d + 1) 0 243 (sectionBytes 243 246) keyOrderFields := by
  refine .cons (.struct (header := [28]) (head 1 (by decide)) (keyPayloadIndex d) (by decide)) ?_
  exact .stop

private def valuePayloadFields : List Traversal.Field :=
  []

private theorem valuePayloadIndex (d : Nat) :
    IndexedFieldsWire .canonical reader.limits (d + 0) 0 247 (sectionBytes 247 248) valuePayloadFields := by
  exact .stop

private def valueOrderFields : List Traversal.Field :=
  [⟨1, .payload .struct, 247, 248⟩]

private theorem valueOrderIndex (d : Nat) :
    IndexedFieldsWire .canonical reader.limits (d + 1) 0 246 (sectionBytes 246 249) valueOrderFields := by
  refine .cons (.struct (header := [28]) (head 1 (by decide)) (valuePayloadIndex d) (by decide)) ?_
  exact .stop

private def fileFields : List Traversal.Field :=
  [⟨1, .payload .i32, 1, 2⟩, ⟨2, .payload .list, 3, 69⟩, ⟨3, .payload .i64, 70, 71⟩,
   ⟨4, .payload .list, 72, 207⟩, ⟨6, .payload .binary, 208, 241⟩, ⟨7, .payload .list, 242, 249⟩]

private theorem fileIndex (d : Nat) :
    IndexedFieldsWire .canonical reader.limits (d + 7) 0 0 (sectionBytes 0 250) fileFields := by
  refine .field (shortInt 0 1 .i32 2 21 4 1 (by decide)) ?_
  refine .cons (.structList (header := [25]) (listHeader := [92]) (head 1 (by decide))
    (.short rfl rfl (by decide))
    (.cons (bytes := sectionBytes 4 17) (rootIndex (d + 5)) (by decide)
    (.cons (bytes := sectionBytes 17 31) (outerIndex (d + 3)) (by decide)
    (.cons (bytes := sectionBytes 31 47) (wrapperIndex (d + 5)) (by decide)
    (.cons (bytes := sectionBytes 47 57) (keyIndex (d + 5)) (by decide)
    (.cons (bytes := sectionBytes 57 69) (valueIndex (d + 5)) (by decide)
      .nil))))) (by decide)) ?_
  refine .field (shortInt 2 3 .i64 5 22 10 1 (by decide)) ?_
  refine .cons (.structList (header := [25]) (listHeader := [28]) (head 1 (by decide))
    (.short rfl rfl (by decide))
    (.cons (bytes := sectionBytes 73 207) (groupIndex d) (by decide)
      .nil) (by decide)) ?_
  refine .field (binary (head := 40) (head 2 (by decide)) 32 (sectionBytes 209 241) rfl (by decide)) ?_
  refine .cons (.structList (header := [25]) (listHeader := [44]) (head 1 (by decide))
    (.short rfl rfl (by decide))
    (.cons (bytes := sectionBytes 243 246) (keyOrderIndex (d + 4)) (by decide)
    (.cons (bytes := sectionBytes 246 249) (valueOrderIndex (d + 4)) (by decide)
      .nil)) (by decide)) ?_
  exact .stop

private theorem small {fs : List Traversal.Field} {id : Int} {t : ValueType} {w : Width}
    {n : Int} (k : Nat) (b : UInt8)
    (span : fs.filter (·.id == id) = [⟨id, .payload t, k, k + 1⟩])
    (octet : footer.drop k = [b] ++ footer.drop (k + 1))
    (value : IntWire reader w [b] n) : FieldAt reader fs id t (IntWire reader w) n :=
  atSpan k [b] span octet value

private theorem schema : SchemaWire reader ⟨2, .payload .list, 3, 69⟩ names
    ⟨4, 17, rootFields⟩ ⟨17, 31, outerFields⟩ ⟨31, 47, wrapperFields⟩
    ⟨47, 57, keyFields⟩ ⟨57, 69, valueFields⟩ := by
  refine ⟨⟨[92], footer.drop 4, .short rfl rfl (by decide), by decide, by rw [slice]; rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  · exact ⟨31, sectionBytes 4 17, footer.drop 17, rfl, rootIndex 31, by decide, by rw [slice]; rfl, rfl⟩
  · exact ⟨31, sectionBytes 17 31, footer.drop 31, rfl, outerIndex 29, by decide, by rw [slice]; rfl, rfl⟩
  · exact ⟨31, sectionBytes 31 47, footer.drop 47, rfl, wrapperIndex 31, by decide, by rw [slice]; rfl, rfl⟩
  · exact ⟨31, sectionBytes 47 57, footer.drop 57, rfl, keyIndex 31, by decide, by rw [slice]; rfl, rfl⟩
  · exact ⟨31, sectionBytes 57 69, footer.drop 69, rfl, valueIndex 31, by decide, by rw [slice]; rfl, rfl⟩
  · refine .requiredRoot rfl rfl rfl (small 5 0 rfl rfl ?_)
      (atSpan 7 (sectionBytes 7 14) rfl rfl ?_) (small 15 2 rfl rfl ?_)
    · exact .int _ (.last 0 (by decide)) (by decide) (by decide)
    · exact text (len := 6) (bs := sectionBytes 8 14) (by decide +kernel) rfl (by decide)
    · exact .int _ (.last 2 (by decide)) (by decide) (by decide)
  · refine ⟨rfl, rfl, small 18 2 rfl rfl ?_, atSpan 20 (sectionBytes 20 22) rfl rfl ?_,
      small 23 2 rfl rfl ?_⟩
    · exact .int _ (.last 2 (by decide)) (by decide) (by decide)
    · exact text (len := 1) (bs := sectionBytes 21 22) (by decide +kernel) rfl (by decide)
    · exact .int _ (.last 2 (by decide)) (by decide) (by decide)
  · refine ⟨rfl, rfl, small 32 4 rfl rfl ?_, atSpan 34 (sectionBytes 34 44) rfl rfl ?_,
      small 45 4 rfl rfl ?_⟩
    · exact .int _ (.last 4 (by decide)) (by decide) (by decide)
    · exact text (len := 9) (bs := sectionBytes 35 44) (by decide +kernel) rfl (by decide)
    · exact .int _ (.last 4 (by decide)) (by decide) (by decide)
  · refine .leaf false (small 48 2 rfl rfl ?_) rfl (small 50 0 rfl rfl ?_)
      (atSpan 52 (sectionBytes 52 56) rfl rfl ?_) rfl
    · exact .int _ (.last 2 (by decide)) (by decide) (by decide)
    · exact .int _ (.last 0 (by decide)) (by decide) (by decide)
    · exact text (len := 3) (bs := sectionBytes 53 56) (by decide +kernel) rfl (by decide)
  · refine .leaf true (small 58 2 rfl rfl ?_) rfl (small 60 2 rfl rfl ?_)
      (atSpan 62 (sectionBytes 62 68) rfl rfl ?_) rfl
    · exact .int _ (.last 2 (by decide)) (by decide) (by decide)
    · exact .int _ (.last 2 (by decide)) (by decide) (by decide)
    · exact text (len := 5) (bs := sectionBytes 63 68) (by decide +kernel) rfl (by decide)
  · refine ⟨⟨27, 30, 28, 29, rfl, ?_, ?_⟩, .inr (small 25 2 rfl rfl ?_)⟩
    · exact ⟨31, sectionBytes 27 30, footer.drop 30, rfl, logicalIndex 30, by decide, by rw [slice]; rfl, rfl⟩
    · exact ⟨31, sectionBytes 28 29, footer.drop 29, rfl, emptyMapIndex 31, by decide, by rw [slice]; rfl, rfl⟩
    · exact .int _ (.last 2 (by decide)) (by decide) (by decide)

private theorem codes : ListWire reader .i32 (IntWire reader .i32) [37, 6, 0] [3, 0] := by
  refine ⟨[37], [6, 0], rfl, .short rfl rfl (by decide),
    .cons (bytes := [6]) ?_ (.cons (bytes := [0]) ?_ .nil), by decide⟩
  all_goals exact .int _ (VarintWire.single (by decide) (by decide)) (by decide) (by decide)

private theorem keyColumn : Int32ColumnFields reader keyColumnFields binding.key.metadata := by
  have path : ListWire reader .binary (TextWire reader) (sectionBytes 85 102) ["m", "key_value", "key"] := by
    refine ⟨[56], sectionBytes 86 102, rfl, .short rfl rfl (by decide),
      .cons (bytes := sectionBytes 86 88) ?_ (.cons (bytes := sectionBytes 88 98) ?_
        (.cons (bytes := sectionBytes 98 102) ?_ .nil)), by decide⟩
    · exact text (len := 1) (bs := sectionBytes 87 88) (by decide +kernel) rfl (by decide)
    · exact text (len := 9) (bs := sectionBytes 89 98) (by decide +kernel) rfl (by decide)
    · exact text (len := 3) (bs := sectionBytes 99 102) (by decide +kernel) rfl (by decide)
  refine ⟨rfl, small 79 2 rfl rfl ?_, atSpan 81 [37, 6, 0] rfl rfl codes,
    atSpan 85 (sectionBytes 85 102) rfl rfl path, small 103 0 rfl rfl ?_, small 105 14 rfl rfl ?_,
    small 107 98 rfl rfl ?_, small 109 98 rfl rfl ?_, small 111 8 rfl rfl ?_, rfl, rfl, rfl, rfl⟩
  all_goals exact .int _ (VarintWire.single (by decide) (by decide)) (by decide) (by decide)

private theorem keyChunk : Int32ChunkFields reader keyChunkFields binding.key := by
  refine ⟨by simp [keyChunkFields], .inl rfl, small 76 0 rfl rfl ?_, ?_, rfl, rfl, rfl, rfl⟩
  · exact .int _ (.last 0 (by decide)) (by decide) (by decide)
  · exact ⟨78, sectionBytes 78 133, footer.drop 133, 31, keyColumnFields, rfl,
      by rw [slice]; rfl, rfl, keyColumnIndex 29, by decide, keyColumn⟩

private theorem valueColumn : Int32ColumnFields reader valueColumnFields binding.value.metadata := by
  have path : ListWire reader .binary (TextWire reader) (sectionBytes 144 163) ["m", "key_value", "value"] := by
    refine ⟨[56], sectionBytes 145 163, rfl, .short rfl rfl (by decide),
      .cons (bytes := sectionBytes 145 147) ?_ (.cons (bytes := sectionBytes 147 157) ?_
        (.cons (bytes := sectionBytes 157 163) ?_ .nil)), by decide⟩
    · exact text (len := 1) (bs := sectionBytes 146 147) (by decide +kernel) rfl (by decide)
    · exact text (len := 9) (bs := sectionBytes 148 157) (by decide +kernel) rfl (by decide)
    · exact text (len := 5) (bs := sectionBytes 158 163) (by decide +kernel) rfl (by decide)
  refine ⟨rfl, small 138 2 rfl rfl ?_, atSpan 140 [37, 6, 0] rfl rfl codes,
    atSpan 144 (sectionBytes 144 163) rfl rfl path, small 164 0 rfl rfl ?_, small 166 14 rfl rfl ?_,
    small 168 74 rfl rfl ?_, small 170 74 rfl rfl ?_, small 172 106 rfl rfl ?_, rfl, rfl, rfl, rfl⟩
  all_goals exact .int _ (VarintWire.single (by decide) (by decide)) (by decide) (by decide)

private theorem valueChunk : Int32ChunkFields reader valueChunkFields binding.value := by
  refine ⟨by simp [valueChunkFields], .inl rfl, small 135 0 rfl rfl ?_, ?_, rfl, rfl, rfl, rfl⟩
  · exact .int _ (.last 0 (by decide)) (by decide) (by decide)
  · exact ⟨137, sectionBytes 137 195, footer.drop 195, 31, valueColumnFields, rfl,
      by rw [slice]; rfl, rfl, valueColumnIndex 29, by decide, valueColumn⟩

private theorem groupWire : Int32GroupFields reader groupFields rg := by
  refine ⟨?_, atSpan 197 [172, 1] rfl rfl total, small 200 10 rfl rfl ?_,
    small 202 8 rfl rfl ?_, atSpan 204 [172, 1] rfl rfl total⟩
  · exact ⟨74, 196, rfl, [44], sectionBytes 75 196, footer.drop 196, [keyChunkFields, valueChunkFields],
      .short rfl rfl (by decide), by decide,
      .cons (bytes := sectionBytes 75 134) (keyChunkIndex 28) (by decide)
        (.cons (bytes := sectionBytes 134 196) (valueChunkIndex 28) (by decide) .nil),
      .cons keyChunk (.cons valueChunk .nil), by rw [slice]; rfl, rfl⟩
  all_goals exact .int _ (VarintWire.single (by decide) (by decide)) (by decide) (by decide)

private theorem fields : MetadataWire reader fileFields names metadata := by
  have size : reader.source.length = 250 := by rw [reader, Bytes.length_ofList]; rfl
  refine ⟨?_, by simp [fileFields], small 1 4 rfl rfl ?_, rfl, ⟨3, 69, _, _, _, _, _, rfl, schema⟩,
    small 70 10 rfl rfl ?_, ?_, atSpan 208 (sectionBytes 208 241) rfl rfl ?_⟩
  · rw [size]
    exact ⟨31, footer, [], rfl, fileIndex 24, by decide, by simp [slice], rfl⟩
  · exact .int _ (.last 4 (by decide)) (by decide) (by decide)
  · exact .int _ (.last 10 (by decide)) (by decide) (by decide)
  · exact ⟨72, 207, rfl, [28], sectionBytes 73 207, footer.drop 207, [groupFields],
      .short rfl rfl (by decide), by decide,
      .cons (bytes := sectionBytes 73 207) (groupIndex 26) (by decide) .nil,
      .cons groupWire .nil, by rw [slice]; rfl, rfl⟩
  · exact text (len := 32) (bs := sectionBytes 209 241) (by decide +kernel) rfl (by decide)

variable (swap : Bool)

public theorem size : (bytes swap).length = 348 := by
  rw [bytes, MapPage.V2Plain.Examples.source, Bytes.length_ofList]
  rfl

private theorem extract (i j : Nat) :
    (Footer.fileBytes (bytes swap) i j).toList = ((bytes swap).toList.drop i).take (j - i) := by
  simp only [Footer.fileBytes, Bytes.toList, ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]

public theorem fileWire : ∃ fs, MetadataWire ⟨Footer.fileBytes (bytes swap) 90 340, {}, .canonical⟩ fs names metadata := by
  have payload : Footer.fileBytes (bytes swap) 90 340 = Bytes.ofList footer := by
    apply Bytes.ext
    rw [extract, bytes, MapPage.V2Plain.Examples.source, Bytes.toList_ofList, Bytes.toList_ofList]
    rfl
  rw [payload]
  exact ⟨_, fields⟩

public theorem framed : Footer.Framed 250 (bytes swap) ⟨90, 340⟩ := by
  have len : Footer.footerLength (bytes swap) = 250 := by
    rw [Footer.footerLength, size, extract, bytes, MapPage.V2Plain.Examples.source, Bytes.toList_ofList]
    change KBytes.leVal [250, 0, 0, 0] = 250
    decide +kernel
  refine ⟨?_, ?_, by decide, by decide, (size swap).symm, len.symm, by rw [len]⟩
  · apply Bytes.ext
    rw [extract, bytes, MapPage.V2Plain.Examples.source, Bytes.toList_ofList, Footer.magic, Bytes.toList_ofList]
    rfl
  · apply Bytes.ext
    rw [size, extract, bytes, MapPage.V2Plain.Examples.source, Bytes.toList_ofList, Footer.magic, Bytes.toList_ofList]
    rfl

end Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.Fixture
