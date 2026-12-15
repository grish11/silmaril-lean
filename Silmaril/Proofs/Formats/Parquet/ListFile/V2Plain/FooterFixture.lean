module

public import Silmaril.Formats.Parquet.ListFile.V2Plain.ExampleBytes
import Silmaril.Formats.ThriftCompact.Wire.Thms
import all Silmaril.Formats.Parquet.Footer.ColumnOrder.Defs
import all Silmaril.Formats.Parquet.ListFile.Defs

/-! Footer-relative field spans through STOP. Skipped order and statistics
payloads are accounted for in the outer Compact traversal. -/

namespace Silmaril.Proofs.Formats.Parquet.ListFile.V2Plain.Fixture

open Silmaril.Formats Parquet ThriftCompact ThriftCompact.Wire Footer.Wire
open ListFile.V2Plain ListFile.V2Plain.Examples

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

private theorem codesWire :
    ItemsWire (PayloadWire .canonical) [6, 0]
      [.int .i32 3, .int .i32 0] := by
  refine .cons (bytes := [6]) (.int _ (.last 6 (by decide)) (by decide) (by decide)) ?_
  refine .cons (bytes := [0]) (.int _ (.last 0 (by decide)) (by decide) (by decide)) ?_
  exact .nil

private theorem pathWire :
    ItemsWire (PayloadWire .canonical) [2, 120, 115, 4, 108, 105, 115, 116, 7, 101, 108, 101, 109, 101, 110, 116]
      [.binary [120, 115], .binary [108, 105, 115, 116], .binary [101, 108, 101, 109, 101, 110, 116]] := by
  refine .cons (bytes := [2, 120, 115]) (.binary (lengthBytes := [2])
    (VarintWire.single rfl (by decide)) (by decide) (by decide)) ?_
  refine .cons (bytes := [4, 108, 105, 115, 116]) (.binary (lengthBytes := [4])
    (VarintWire.single rfl (by decide)) (by decide) (by decide)) ?_
  refine .cons (bytes := [7, 101, 108, 101, 109, 101, 110, 116]) (.binary (lengthBytes := [7])
    (VarintWire.single rfl (by decide)) (by decide) (by decide)) ?_
  exact .nil

private theorem repsWire :
    ItemsWire (PayloadWire .canonical) [10, 4]
      [.int .i64 5, .int .i64 2] := by
  refine .cons (bytes := [10]) (.int _ (.last 10 (by decide)) (by decide) (by decide)) ?_
  refine .cons (bytes := [4]) (.int _ (.last 4 (by decide)) (by decide) (by decide)) ?_
  exact .nil

private theorem defsWire :
    ItemsWire (PayloadWire .canonical) [2, 2, 4, 6]
      [.int .i64 1, .int .i64 1, .int .i64 2, .int .i64 3] := by
  refine .cons (bytes := [2]) (.int _ (.last 2 (by decide)) (by decide) (by decide)) ?_
  refine .cons (bytes := [2]) (.int _ (.last 2 (by decide)) (by decide) (by decide)) ?_
  refine .cons (bytes := [4]) (.int _ (.last 4 (by decide)) (by decide) (by decide)) ?_
  refine .cons (bytes := [6]) (.int _ (.last 6 (by decide)) (by decide) (by decide)) ?_
  exact .nil

private def emptyListFields : List Traversal.Field :=
  []

private theorem emptyListIndex (d : Nat) :
    IndexedFieldsWire .canonical reader.limits d 0 29 (sectionBytes 29 30) emptyListFields := by
  exact .stop

private def logicalFields : List Traversal.Field :=
  [⟨3, .payload .struct, 29, 30⟩]

private theorem logicalIndex (d : Nat) :
    IndexedFieldsWire .canonical reader.limits (d + 1) 0 28 (sectionBytes 28 31) logicalFields := by
  refine .cons (.struct (header := [60]) (head 3 (by decide)) (emptyListIndex d) (by decide)) ?_
  exact .stop

private def rootFields : List Traversal.Field :=
  [⟨3, .payload .i32, 5, 6⟩, ⟨4, .payload .binary, 7, 14⟩, ⟨5, .payload .i32, 15, 16⟩]

private theorem rootIndex (d : Nat) :
    IndexedFieldsWire .canonical reader.limits d 0 4 (sectionBytes 4 17) rootFields := by
  refine .field (shortInt 0 3 .i32 0 53 0 3 (by decide)) ?_
  refine .field (binary (head := 24) (head 1 (by decide)) 6 [115, 99, 104, 101, 109, 97] rfl (by decide)) ?_
  refine .field (shortInt 4 5 .i32 1 21 2 1 (by decide)) ?_
  exact .stop

private def outerFields : List Traversal.Field :=
  [⟨3, .payload .i32, 18, 19⟩, ⟨4, .payload .binary, 20, 23⟩, ⟨5, .payload .i32, 24, 25⟩,
   ⟨6, .payload .i32, 26, 27⟩, ⟨10, .payload .struct, 28, 31⟩]

private theorem outerIndex (d : Nat) :
    IndexedFieldsWire .canonical reader.limits (d + 2) 0 17 (sectionBytes 17 32) outerFields := by
  refine .field (shortInt 0 3 .i32 1 53 2 3 (by decide)) ?_
  refine .field (binary (head := 24) (head 1 (by decide)) 2 [120, 115] rfl (by decide)) ?_
  refine .field (shortInt 4 5 .i32 1 21 2 1 (by decide)) ?_
  refine .field (shortInt 5 6 .i32 3 21 6 1 (by decide)) ?_
  refine .cons (.struct (header := [76]) (head 4 (by decide)) (logicalIndex d) (by decide)) ?_
  exact .stop

private def wrapperFields : List Traversal.Field :=
  [⟨3, .payload .i32, 33, 34⟩, ⟨4, .payload .binary, 35, 40⟩, ⟨5, .payload .i32, 41, 42⟩]

private theorem wrapperIndex (d : Nat) :
    IndexedFieldsWire .canonical reader.limits d 0 32 (sectionBytes 32 43) wrapperFields := by
  refine .field (shortInt 0 3 .i32 2 53 4 3 (by decide)) ?_
  refine .field (binary (head := 24) (head 1 (by decide)) 4 [108, 105, 115, 116] rfl (by decide)) ?_
  refine .field (shortInt 4 5 .i32 1 21 2 1 (by decide)) ?_
  exact .stop

private def leafFields : List Traversal.Field :=
  [⟨1, .payload .i32, 44, 45⟩, ⟨3, .payload .i32, 46, 47⟩, ⟨4, .payload .binary, 48, 56⟩]

private theorem leafIndex (d : Nat) :
    IndexedFieldsWire .canonical reader.limits d 0 43 (sectionBytes 43 57) leafFields := by
  refine .field (shortInt 0 1 .i32 1 21 2 1 (by decide)) ?_
  refine .field (shortInt 1 3 .i32 1 37 2 2 (by decide)) ?_
  refine .field (binary (head := 24) (head 1 (by decide)) 7 [101, 108, 101, 109, 101, 110, 116] rfl (by decide)) ?_
  exact .stop

private def statsFields : List Traversal.Field :=
  [⟨1, .payload .i32, 103, 104⟩, ⟨2, .payload .i32, 105, 106⟩, ⟨3, .payload .i32, 107, 108⟩]

private theorem statsIndex (d : Nat) :
    IndexedFieldsWire .canonical reader.limits d 0 102 (sectionBytes 102 109) statsFields := by
  refine .field (shortInt 0 1 .i32 0 21 0 1 (by decide)) ?_
  refine .field (shortInt 1 2 .i32 0 21 0 1 (by decide)) ?_
  refine .field (shortInt 2 3 .i32 1 21 2 1 (by decide)) ?_
  exact .stop

private def sizesFields : List Traversal.Field :=
  [⟨2, .payload .list, 111, 114⟩, ⟨3, .payload .list, 115, 120⟩]

private theorem sizesIndex (d : Nat) :
    IndexedFieldsWire .canonical reader.limits (d + 1) 0 110 (sectionBytes 110 121) sizesFields := by
  refine .field (.list (header := [41]) (listHeader := [38]) (type := .i64) (head 2 (by decide))
    (.short rfl rfl (by decide)) repsWire (by decide) (by simp [Value.fieldType, Value.Fits])) ?_
  refine .field (.list (header := [25]) (listHeader := [70]) (type := .i64) (head 1 (by decide))
    (.short rfl rfl (by decide)) defsWire (by decide) (by simp [Value.fieldType, Value.Fits])) ?_
  exact .stop

private def columnFields : List Traversal.Field :=
  [⟨1, .payload .i32, 67, 68⟩, ⟨2, .payload .list, 69, 72⟩, ⟨3, .payload .list, 73, 90⟩,
   ⟨4, .payload .i32, 91, 92⟩, ⟨5, .payload .i64, 93, 94⟩, ⟨6, .payload .i64, 95, 96⟩,
   ⟨7, .payload .i64, 97, 98⟩, ⟨9, .payload .i64, 99, 100⟩, ⟨13, .payload .list, 101, 109⟩,
   ⟨16, .payload .struct, 110, 121⟩]

private theorem columnIndex (d : Nat) :
    IndexedFieldsWire .canonical reader.limits (d + 2) 0 66 (sectionBytes 66 122) columnFields := by
  refine .field (shortInt 0 1 .i32 1 21 2 1 (by decide)) ?_
  refine .field (.list (header := [25]) (listHeader := [37]) (type := .i32) (head 1 (by decide))
    (.short rfl rfl (by decide)) codesWire (by decide) (by simp [Value.fieldType, Value.Fits])) ?_
  refine .field (.list (header := [25]) (listHeader := [56]) (type := .binary) (head 1 (by decide))
    (.short rfl rfl (by decide)) pathWire (by decide) (by simp [Value.fieldType, Value.Fits]; decide)) ?_
  refine .field (shortInt 3 4 .i32 0 21 0 1 (by decide)) ?_
  refine .field (shortInt 4 5 .i64 7 22 14 1 (by decide)) ?_
  refine .field (shortInt 5 6 .i64 41 22 82 1 (by decide)) ?_
  refine .field (shortInt 6 7 .i64 41 22 82 1 (by decide)) ?_
  refine .field (shortInt 7 9 .i64 4 38 8 2 (by decide)) ?_
  refine .cons (.structList (header := [73]) (listHeader := [28]) (head 4 (by decide))
    (.short rfl rfl (by decide))
    (.cons (bytes := sectionBytes 102 109) (statsIndex d) (by decide)
      .nil) (by decide)) ?_
  refine .cons (.struct (header := [60]) (head 3 (by decide)) (sizesIndex d) (by decide)) ?_
  exact .stop

private def chunkFields : List Traversal.Field :=
  [⟨2, .payload .i64, 64, 65⟩, ⟨3, .payload .struct, 66, 122⟩]

private theorem chunkIndex (d : Nat) :
    IndexedFieldsWire .canonical reader.limits (d + 3) 0 63 (sectionBytes 63 123) chunkFields := by
  refine .field (shortInt 0 2 .i64 0 38 0 2 (by decide)) ?_
  refine .cons (.struct (header := [28]) (head 1 (by decide)) (columnIndex d) (by decide)) ?_
  exact .stop

private def groupFields : List Traversal.Field :=
  [⟨1, .payload .list, 62, 123⟩, ⟨2, .payload .i64, 124, 125⟩, ⟨3, .payload .i64, 126, 127⟩,
   ⟨5, .payload .i64, 128, 129⟩, ⟨6, .payload .i64, 130, 131⟩]

private theorem groupIndex (d : Nat) :
    IndexedFieldsWire .canonical reader.limits (d + 5) 0 61 (sectionBytes 61 132) groupFields := by
  refine .cons (.structList (header := [25]) (listHeader := [28]) (head 1 (by decide))
    (.short rfl rfl (by decide))
    (.cons (bytes := sectionBytes 63 123) (chunkIndex d) (by decide)
      .nil) (by decide)) ?_
  refine .field (shortInt 1 2 .i64 41 22 82 1 (by decide)) ?_
  refine .field (shortInt 2 3 .i64 5 22 10 1 (by decide)) ?_
  refine .field (shortInt 3 5 .i64 4 38 8 2 (by decide)) ?_
  refine .field (shortInt 5 6 .i64 41 22 82 1 (by decide)) ?_
  exact .stop

private def orderPayloadFields : List Traversal.Field :=
  []

private theorem orderPayloadIndex (d : Nat) :
    IndexedFieldsWire .canonical reader.limits d 0 169 (sectionBytes 169 170) orderPayloadFields := by
  exact .stop

private def orderFields : List Traversal.Field :=
  [⟨1, .payload .struct, 169, 170⟩]

private theorem orderIndex (d : Nat) :
    IndexedFieldsWire .canonical reader.limits (d + 1) 0 168 (sectionBytes 168 171) orderFields := by
  refine .cons (.struct (header := [28]) (head 1 (by decide)) (orderPayloadIndex d) (by decide)) ?_
  exact .stop

private def fileFields : List Traversal.Field :=
  [⟨1, .payload .i32, 1, 2⟩, ⟨2, .payload .list, 3, 57⟩, ⟨3, .payload .i64, 58, 59⟩,
   ⟨4, .payload .list, 60, 132⟩, ⟨6, .payload .binary, 133, 166⟩, ⟨7, .payload .list, 167, 171⟩]

private theorem fileIndex (d : Nat) :
    IndexedFieldsWire .canonical reader.limits (d + 7) 0 0 (sectionBytes 0 172) fileFields := by
  refine .field (shortInt 0 1 .i32 2 21 4 1 (by decide)) ?_
  refine .cons (.structList (header := [25]) (listHeader := [76]) (head 1 (by decide))
    (.short rfl rfl (by decide))
    (.cons (bytes := sectionBytes 4 17) (rootIndex (d + 5)) (by decide)
    (.cons (bytes := sectionBytes 17 32) (outerIndex (d + 3)) (by decide)
    (.cons (bytes := sectionBytes 32 43) (wrapperIndex (d + 5)) (by decide)
    (.cons (bytes := sectionBytes 43 57) (leafIndex (d + 5)) (by decide)
      .nil)))) (by decide)) ?_
  refine .field (shortInt 2 3 .i64 5 22 10 1 (by decide)) ?_
  refine .cons (.structList (header := [25]) (listHeader := [28]) (head 1 (by decide))
    (.short rfl rfl (by decide))
    (.cons (bytes := sectionBytes 61 132) (groupIndex d) (by decide)
      .nil) (by decide)) ?_
  refine .field (binary (head := 40) (head 2 (by decide)) 32 (sectionBytes 134 166) rfl (by decide)) ?_
  refine .cons (.structList (header := [25]) (listHeader := [28]) (head 1 (by decide))
    (.short rfl rfl (by decide))
    (.cons (bytes := sectionBytes 168 171) (orderIndex (d + 4)) (by decide)
      .nil) (by decide)) ?_
  exact .stop

private theorem small {fs : List Traversal.Field} {id : Int} {t : ValueType} {w : Width}
    {n : Int} (k : Nat) (b : UInt8)
    (span : fs.filter (·.id == id) = [⟨id, .payload t, k, k + 1⟩])
    (octet : footer.drop k = [b] ++ footer.drop (k + 1))
    (value : IntWire reader w [b] n) : FieldAt reader fs id t (IntWire reader w) n :=
  atSpan k [b] span octet value

private theorem schema : SchemaWire reader ⟨2, .payload .list, 3, 57⟩ names
    ⟨4, 17, rootFields⟩ ⟨17, 32, outerFields⟩ ⟨32, 43, wrapperFields⟩ ⟨43, 57, leafFields⟩ := by
  refine ⟨⟨[76], footer.drop 4, .short rfl rfl (by decide), by decide, by rw [slice]; rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ⟨rfl, rfl, rfl⟩, ?_⟩
  · exact ⟨31, sectionBytes 4 17, footer.drop 17, rfl, rootIndex 31, by decide, by rw [slice]; rfl, rfl⟩
  · exact ⟨31, sectionBytes 17 32, footer.drop 32, rfl, outerIndex 29, by decide, by rw [slice]; rfl, rfl⟩
  · exact ⟨31, sectionBytes 32 43, footer.drop 43, rfl, wrapperIndex 31, by decide, by rw [slice]; rfl, rfl⟩
  · exact ⟨31, sectionBytes 43 57, footer.drop 57, rfl, leafIndex 31, by decide, by rw [slice]; rfl, rfl⟩
  · refine .requiredRoot rfl rfl rfl (small 5 0 rfl rfl ?_)
      (atSpan 7 (sectionBytes 7 14) rfl rfl ?_) (small 15 2 rfl rfl ?_)
    · exact .int _ (.last 0 (by decide)) (by decide) (by decide)
    · exact text (len := 6) (bs := sectionBytes 8 14) (by decide +kernel) rfl (by decide)
    · exact .int _ (.last 2 (by decide)) (by decide) (by decide)
  · refine ⟨rfl, rfl, small 18 2 rfl rfl ?_, atSpan 20 (sectionBytes 20 23) rfl rfl ?_,
      small 24 2 rfl rfl ?_⟩
    · exact .int _ (.last 2 (by decide)) (by decide) (by decide)
    · exact text (len := 2) (bs := sectionBytes 21 23) (by decide +kernel) rfl (by decide)
    · exact .int _ (.last 2 (by decide)) (by decide) (by decide)
  · refine ⟨rfl, rfl, small 33 4 rfl rfl ?_, atSpan 35 (sectionBytes 35 40) rfl rfl ?_,
      small 41 2 rfl rfl ?_⟩
    · exact .int _ (.last 4 (by decide)) (by decide) (by decide)
    · exact text (len := 4) (bs := sectionBytes 36 40) (by decide +kernel) rfl (by decide)
    · exact .int _ (.last 2 (by decide)) (by decide) (by decide)
  · refine .leaf true (small 44 2 rfl rfl ?_) rfl (small 46 2 rfl rfl ?_)
      (atSpan 48 (sectionBytes 48 56) rfl rfl ?_) rfl
    · exact .int _ (.last 2 (by decide)) (by decide) (by decide)
    · exact .int _ (.last 2 (by decide)) (by decide) (by decide)
    · exact text (len := 7) (bs := sectionBytes 49 56) (by decide +kernel) rfl (by decide)
  · have len : reader.source.length = 172 := by rw [reader, Bytes.length_ofList]; rfl
    simp only [Footer.ColumnOrder.Slot.within, len]
    decide
  · refine ⟨⟨28, 31, 29, 30, rfl, ?_, ?_⟩, .inr (small 26 6 rfl rfl ?_)⟩
    · exact ⟨31, sectionBytes 28 31, footer.drop 31, rfl, logicalIndex 30, by decide, by rw [slice]; rfl, rfl⟩
    · exact ⟨31, sectionBytes 29 30, footer.drop 30, rfl, emptyListIndex 31, by decide, by rw [slice]; rfl, rfl⟩
    · exact .int _ (.last 6 (by decide)) (by decide) (by decide)

private theorem column : Int32ColumnFields reader columnFields chunk.metadata := by
  have codes : ListWire reader .i32 (IntWire reader .i32) [37, 6, 0] [3, 0] := by
    refine ⟨[37], [6, 0], rfl, .short rfl rfl (by decide),
      .cons (bytes := [6]) ?_ (.cons (bytes := [0]) ?_ .nil), by decide⟩
    all_goals exact .int _ (VarintWire.single (by decide) (by decide)) (by decide) (by decide)
  have path : ListWire reader .binary (TextWire reader) (sectionBytes 73 90) ["xs", "list", "element"] := by
    refine ⟨[56], sectionBytes 74 90, rfl, .short rfl rfl (by decide),
      .cons (bytes := sectionBytes 74 77) ?_ (.cons (bytes := sectionBytes 77 82) ?_
        (.cons (bytes := sectionBytes 82 90) ?_ .nil)), by decide⟩
    · exact text (len := 2) (bs := sectionBytes 75 77) (by decide +kernel) rfl (by decide)
    · exact text (len := 4) (bs := sectionBytes 78 82) (by decide +kernel) rfl (by decide)
    · exact text (len := 7) (bs := sectionBytes 83 90) (by decide +kernel) rfl (by decide)
  refine ⟨rfl, small 67 2 rfl rfl ?_, atSpan 69 [37, 6, 0] rfl rfl codes,
    atSpan 73 (sectionBytes 73 90) rfl rfl path, small 91 0 rfl rfl ?_, small 93 14 rfl rfl ?_,
    small 95 82 rfl rfl ?_, small 97 82 rfl rfl ?_, small 99 8 rfl rfl ?_, rfl, rfl, rfl, rfl⟩
  all_goals exact .int _ (VarintWire.single (by decide) (by decide)) (by decide) (by decide)

private theorem chunkWire : Int32ChunkFields reader chunkFields chunk := by
  refine ⟨by simp [chunkFields], .inl rfl, small 64 0 rfl rfl ?_, ?_, rfl, rfl, rfl, rfl⟩
  · exact .int _ (.last 0 (by decide)) (by decide) (by decide)
  · exact ⟨66, sectionBytes 66 122, footer.drop 122, 31, columnFields, rfl,
      by rw [slice]; rfl, rfl, columnIndex 29, by decide, column⟩

private theorem groupWire : Int32GroupFields reader groupFields rg := by
  refine ⟨?_, small 124 82 rfl rfl ?_, small 126 10 rfl rfl ?_,
    small 128 8 rfl rfl ?_, small 130 82 rfl rfl ?_⟩
  · exact ⟨62, 123, rfl, [28], sectionBytes 63 123, footer.drop 123, [chunkFields],
      .short rfl rfl (by decide), by decide,
      .cons (bytes := sectionBytes 63 123) (chunkIndex 28) (by decide) .nil,
      .cons chunkWire .nil, by rw [slice]; rfl, rfl⟩
  all_goals exact .int _ (VarintWire.single (by decide) (by decide)) (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem fields : MetadataWire reader fileFields names metadata := by
  have size : reader.source.length = 172 := by rw [reader, Bytes.length_ofList]; rfl
  refine ⟨?_, by simp [fileFields], small 1 4 rfl rfl ?_, rfl, ⟨3, 57, _, _, _, _, rfl, schema⟩,
    small 58 10 rfl rfl ?_, ?_, atSpan 133 (sectionBytes 133 166) rfl rfl ?_⟩
  · rw [size]
    exact ⟨31, footer, [], rfl, fileIndex 24, by decide, by simp [slice], rfl⟩
  · exact .int _ (.last 4 (by decide)) (by decide) (by decide)
  · exact .int _ (.last 10 (by decide)) (by decide) (by decide)
  · exact ⟨60, 132, rfl, [28], sectionBytes 61 132, footer.drop 132, [groupFields],
      .short rfl rfl (by decide), by decide,
      .cons (bytes := sectionBytes 61 132) (groupIndex 26) (by decide) .nil,
      .cons groupWire .nil, by rw [slice]; rfl, rfl⟩
  · exact text (len := 32) (bs := sectionBytes 134 166) (by decide +kernel) rfl (by decide)

public theorem size : bytes.length = 225 := by
  rw [bytes, ListPage.V2Plain.Examples.source, Bytes.length_ofList]
  rfl

private theorem extract (i j : Nat) :
    (Footer.fileBytes bytes i j).toList = (bytes.toList.drop i).take (j - i) := by
  simp only [Footer.fileBytes, Bytes.toList, ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]

public theorem fileWire : ∃ fs, MetadataWire ⟨Footer.fileBytes bytes 45 217, {}, .canonical⟩ fs names metadata := by
  have payload : Footer.fileBytes bytes 45 217 = Bytes.ofList footer := by
    apply Bytes.ext
    rw [extract, bytes, ListPage.V2Plain.Examples.source, Bytes.toList_ofList, Bytes.toList_ofList]
    rfl
  rw [payload]
  exact ⟨_, fields⟩

public theorem framed : Footer.Framed 172 bytes ⟨45, 217⟩ := by
  have len : Footer.footerLength bytes = 172 := by
    rw [Footer.footerLength, size, extract, bytes, ListPage.V2Plain.Examples.source, Bytes.toList_ofList]
    change KBytes.leVal [172, 0, 0, 0] = 172
    decide +kernel
  refine ⟨?_, ?_, by decide, by decide, size.symm, len.symm, by rw [len]⟩
  · apply Bytes.ext
    rw [extract, bytes, ListPage.V2Plain.Examples.source, Bytes.toList_ofList, Footer.magic, Bytes.toList_ofList]
    rfl
  · apply Bytes.ext
    rw [size, extract, bytes, ListPage.V2Plain.Examples.source, Bytes.toList_ofList, Footer.magic, Bytes.toList_ofList]
    rfl

end Silmaril.Proofs.Formats.Parquet.ListFile.V2Plain.Fixture
