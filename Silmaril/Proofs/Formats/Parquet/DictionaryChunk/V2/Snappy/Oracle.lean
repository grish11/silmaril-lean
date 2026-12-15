module

public import Silmaril.Formats.Parquet.DictionaryChunk.V2.Snappy.ExampleBytes
public import Silmaril.Formats.Parquet.DictionaryChunk.V2.Snappy.Thms
import all Silmaril.Proofs.Formats.Parquet.DictionaryChunk.V2.Fallback.Oracle
import Silmaril.Formats.ThriftCompact.Wire.Thms

namespace Silmaril.Proofs.Formats.Parquet.DictionaryChunk.V2.Snappy.Oracle

open Silmaril.Formats Silmaril.Formats.Parquet
open DictionaryChunk DictionaryChunk.V2.Snappy DictionaryChunk.V2.Snappy.Examples
open Page.HeaderWire ThriftCompact.Wire

private def dict : Dictionary :=
  ⟨⟨⟨8, 10, none, .dictionary ⟨2, 0, some false⟩⟩, ⟨4, 18⟩, ⟨18, 28⟩⟩, #[7, -4]⟩

private def a (c : Bool) : Data :=
  ⟨⟨⟨5, if c then 7 else 5, none, .dataV2 ⟨4, 1, 4, 8, 2, 0, c⟩⟩, ⟨28, 52⟩, ⟨52, stop c - 38⟩⟩,
    c, 8, .ofList [3, 13], ids c, [1, 3, 2], [some 7, none, some (-4), some 7]⟩

private def b (c : Bool) : Data :=
  let words := [248, 255, 255, 255, 9, 0, 0, 0, 0, 0, 0, 0]
  ⟨⟨⟨14, 14, none, .dataV2 ⟨4, 1, 4, 0, 2, 0, false⟩⟩,
    ⟨stop c - 38, stop c - 14⟩, ⟨stop c - 14, stop c⟩⟩,
    false, 0, .ofList [3, 11], words, words, [some (-8), some 9, none, some 0]⟩

private theorem leading : DictionaryWire {} dictionaryHeader dict.frame.value := by
  let inner : List (Int × Value) := [(1, .int .i32 2), (2, .int .i32 0), (3, .bool false)]
  refine ⟨inner, 2, some false, ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩
  · exact FieldsWire.i32 0x15 4 1 (by decide) <|
      FieldsWire.i32 0x15 16 1 (by decide) <|
      FieldsWire.i32 0x15 20 1 (by decide) <|
      FieldsWire.struct (rest := [0]) 0x4c 4 (by decide)
        (FieldsWire.i32 0x15 4 1 (by decide) <|
          FieldsWire.i32 0x15 0 1 (by decide) <|
          FieldsWire.bool 0x12 1 false (by decide) (.stop 3)) (.stop 7)
  · simp [Fits, Value.Fits, FieldsFit, inner]

private theorem compressedHeader : HeaderV2Wire {} (indexedHeader true) (a true).frame.value := by
  let inner : List (Int × Value) :=
    [(1, .int .i32 4), (2, .int .i32 1), (3, .int .i32 4), (4, .int .i32 8),
      (5, .int .i32 2), (6, .int .i32 0), (7, .bool true), (8, .struct [])]
  refine ⟨[(1, .int .i32 3), (2, .int .i32 5), (3, .int .i32 7), (8, .struct inner)], ?_, ?_, ?_⟩
  · exact FieldsWire.i32 0x15 6 1 (by decide) <|
      FieldsWire.i32 0x15 10 1 (by decide) <|
      FieldsWire.i32 0x15 14 1 (by decide) <|
      FieldsWire.struct (rest := [0]) 0x5c 5 (by decide)
        (FieldsWire.i32 0x15 8 1 (by decide) <|
          FieldsWire.i32 0x15 2 1 (by decide) <|
          FieldsWire.i32 0x15 8 1 (by decide) <|
          FieldsWire.i32 0x15 16 1 (by decide) <|
          FieldsWire.i32 0x15 4 1 (by decide) <|
          FieldsWire.i32 0x15 0 1 (by decide) <|
          FieldsWire.bool 0x11 1 true (by decide) <|
          FieldsWire.struct (payload := [0]) (rest := [0]) 0x1c 1 (by decide)
            (.stop 0) (.stop 8)) (.stop 8)
  · simp [Fits, Value.Fits, FieldsFit, inner]
  · refine ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, inner, _, rfl, rfl, ?_⟩
    exact ⟨rfl, rfl, rfl, by decide, rfl, rfl, rfl, .inr rfl, by decide⟩

private theorem framed (c : Bool) (tail : List UInt8) :
    DictionaryFrames limits.page (source c tail) ⟨4, stop c⟩ dict.frame [(a c).frame, (b c).frame] := by
  have indexed : HeaderV2Wire {} (indexedHeader c) (a c).frame.value := by
    cases c
    · exact V2.Oracle.headers.2
    · exact compressedHeader
  have plain : HeaderV2Wire {} V2.Fallback.Examples.plainHeader (b c).frame.value := Fallback.Oracle.plain
  refine ⟨?_, by cases c <;> decide,
    ⟨by cases c <;> decide, rfl, by cases c <;> decide, rfl, rfl, by cases c <;> decide⟩, ?_, by cases c <;> decide,
    .cons ⟨?_, ?_, by cases c <;> decide⟩ (.cons ⟨?_, ?_, by cases c <;> decide⟩ (.nil _))⟩
  · cases c <;> simp [source, dictionaryHeader, indexedHeader, ids, V2.Examples.dataHeader,
      V2.Fallback.Examples.plainHeader, stop]
  · simp only [sourceSlice, source, Bytes.toList_ofList]
    exact leading
  · cases c <;> constructor <;> decide
  · cases c <;> simp only [sourceSlice, source, Bytes.toList_ofList] <;> exact indexed
  · cases c <;> constructor <;> decide
  · cases c <;> simp only [sourceSlice, source, Bytes.toList_ofList] <;> exact plain

private theorem payload (c : Bool) (tail : List UInt8) (f : Page.Frame) :
    (body (source c tail) f).toList = sourceSlice (source c tail) f.payload.start f.payload.stop := by
  simp [body, Footer.fileBytes, Bytes.toList, ByteArray.data_extract, Array.toList_extract,
    List.extract_eq_take_drop, sourceSlice]

private theorem literal (n tag : UInt8) (xs : List UInt8) (small : n.toNat < 128)
    (kind : tag.toNat % 4 = 0) (short : tag.toNat / 4 < 60)
    (size : xs.length = tag.toNat / 4 + 1) (len : xs.length = n.toNat) :
    Compression.Snappy.Wire.Decodes (n :: tag :: xs) xs := by
  refine ⟨⟨n.toNat, [.literal xs]⟩,
    ⟨[n], tag :: xs, rfl, ⟨.last n small, le_trans small.le (by decide)⟩, ?_, ?_⟩,
    .cons (.literal xs) (.nil _)⟩
  · simpa using Compression.Snappy.Wire.Elements.cons (.literalShort kind short size) .nil
  · simpa [Compression.Snappy.tagsSize, Compression.Snappy.Tag.size] using len

private theorem witnessed (c : Bool) (tail : List UInt8) :
    ColumnWire limits (source c tail) (stop c) ⟨"x", .optional⟩ 8 (column c) ⟨4, stop c⟩ dict [a c, b c] := by
  have old := Fallback.Oracle.witnessed []
  refine ⟨rfl, rfl, rfl, rfl, rfl, le_refl _, le_refl _, rfl, rfl, rfl,
    framed c tail, ?_, by simp, ?_, rfl, by decide⟩
  · refine ⟨⟨some false, rfl⟩, rfl, ?_, rfl, by decide, by decide, by decide⟩
    refine ⟨[7, 0, 0, 0, 252, 255, 255, 255], ?_, ?_⟩
    · rw [payload]
      simp only [sourceSlice, source, Bytes.toList_ofList]
      exact literal 8 28 [7, 0, 0, 0, 252, 255, 255, 255] (by decide) (by decide) (by decide) (by decide) rfl
    · have words := old.first.words
      rw [Fallback.Oracle.payload] at words
      simp only [sourceSlice, V2.Fallback.Examples.source, V2.Examples.source, Bytes.toList_ofList] at words
      exact words
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    constructor
    · have w := old.data (.indexed Fallback.Oracle.a) (.head _)
      refine ⟨by cases c <;> rfl, ?_, w.mask, ?_, .inr ⟨rfl, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · cases c <;> rw [payload] <;> simp only [sourceSlice, source, Bytes.toList_ofList] <;> rfl
      · cases c
        · rfl
        · exact literal 3 8 _ (by decide) (by decide) (by decide) rfl rfl
      · refine ⟨1, [3, 2], [0, 1, 0], rfl, w.width, ?_, ?_, ?_, w.ids, ?_, w.lookup⟩
        all_goals cases c <;> decide +kernel
      all_goals cases c <;> decide +kernel
    · have w := old.data (.plain Fallback.Oracle.b) (.tail _ (.head _))
      refine ⟨rfl, ?_, w.mask, rfl, .inl ⟨rfl, w.values⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · cases c <;> rw [payload] <;> simp only [sourceSlice, source, Bytes.toList_ofList] <;> rfl
      all_goals cases c <;> decide +kernel

public theorem chunk (c : Bool) (tail : List UInt8) :
    let s := source c tail
    let m := column c
    ∃ (d : Dictionary) (i p : Data),
      ColumnWire limits s (stop c) ⟨"x", .optional⟩ 8 m ⟨4, stop c⟩ d [i, p] ∧
      i.tag = 8 ∧ i.compressed = c ∧ p.tag = 0 ∧ p.compressed = false ∧
      Page.readChunk limits.page s ⟨4, stop c⟩ = .ok [d.frame, i.frame, p.frame] ∧
      Snapshot.FlatInt32Dictionary.V2.Layout.Accounted m [d.frame, i.frame, p.frame] ∧
      storedBytes s d [i, p] = stop c - 4 ∧ expandedBytes d [i, p] = 89 ∧
      Date.Leaf.Dictionary.Snappy.readEntries { toLimits := limits } s d.frame = .ok [7, -4] ∧
      ([i.page .optional, p.page .optional].mapM (Internal.decodePage limits s (some d))).map List.flatten =
        .ok V2.Fallback.Examples.slots ∧
      DictionaryChunk.scanColumn limits s (stop c) ⟨"x", .optional⟩ 8 m = .error .columnCodec := by
  intro s m
  have w := witnessed c tail
  have declared : Declared m dict [a c, b c] := by
    refine ⟨by simp [m, column, V2.Fallback.Examples.column, V2.Examples.column], ?_, ?_⟩
    · simp [m, column, V2.Fallback.Examples.column, V2.Examples.column, a, b]
    · cases c <;> decide +kernel
  obtain ⟨read, _, decode, _⟩ := w.slots
  refine ⟨dict, a c, b c, w, rfl, rfl, rfl, rfl, w.framed.2.1, w.declared_iff.mp declared,
    ?_, by cases c <;> decide +kernel, read, decode, ?_⟩
  · have size := w.sizes.2.2
    change (stop c : Int) - 4 = ↑(storedBytes s dict [a c, b c]) at size
    omega
  · exact (ColumnWire.refused (limits := {}) (c := ⟨0, m, none, none, none, none⟩) w).1

public theorem dictionary_limit (c : Bool) (tail : List UInt8) :
    ∃ f fs, Page.readChunk limits.page (source c tail) ⟨4, stop c⟩ = .ok (f :: fs) ∧
      f.value.compressedSize = 10 ∧ f.value.uncompressedSize = 8 ∧
      Date.Leaf.Dictionary.Snappy.readEntries
        { toLimits := { limits with scalar := { limits.scalar with uncompressedBytes := 7 } } }
        (source c tail) f = .error (.payload .outputLimit) := by
  refine ⟨dict.frame, _, (witnessed c tail).framed.2.1, rfl, rfl, ?_⟩
  rfl

end Silmaril.Proofs.Formats.Parquet.DictionaryChunk.V2.Snappy.Oracle
