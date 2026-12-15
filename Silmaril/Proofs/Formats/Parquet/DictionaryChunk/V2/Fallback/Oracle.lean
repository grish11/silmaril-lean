module

public import Silmaril.Formats.Parquet.DictionaryChunk.V2.Fallback.ExampleBytes
import Silmaril.Formats.Parquet.DictionaryChunk.V2.Fallback.Thms
import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Thms
import Silmaril.Formats.ThriftCompact.Wire.Thms
import Silmaril.Proofs.Formats.Parquet.DictionaryChunk.V2.Oracle

namespace Silmaril.Proofs.Formats.Parquet.DictionaryChunk.V2.Fallback.Oracle

open Silmaril.Formats Silmaril.Formats.Parquet
open DictionaryChunk DictionaryChunk.V2.Fallback DictionaryChunk.V2.Fallback.Examples
open Page.HeaderWire ThriftCompact.Wire
open Silmaril.Proofs.Formats.Parquet.DictionaryChunk.V2.Oracle (headers packed)

private def dict : Dictionary :=
  ⟨⟨⟨8, 8, none, .dictionary ⟨2, 0, some false⟩⟩, ⟨4, 18⟩, ⟨18, 26⟩⟩, #[7, -4]⟩

private def a : V2.Block :=
  ⟨⟨⟨5, 5, none, .dataV2 ⟨4, 1, 4, 8, 2, 0, false⟩⟩, ⟨26, 50⟩, ⟨50, 55⟩⟩,
    false, .ofList [3, 13], 1, [3, 2], [0, 1, 0], [some 7, none, some (-4), some 7]⟩

private def b : PlainBlock :=
  ⟨⟨⟨14, 14, none, .dataV2 ⟨4, 1, 4, 0, 2, 0, false⟩⟩, ⟨55, 79⟩, ⟨79, 93⟩⟩,
    false, .ofList [3, 11], [248, 255, 255, 255, 9, 0, 0, 0, 0, 0, 0, 0],
    [some (-8), some 9, none, some 0]⟩

private theorem plain : HeaderV2Wire {} plainHeader b.frame.value := by
  let inner : List (Int × Value) :=
    [(1, .int .i32 4), (2, .int .i32 1), (3, .int .i32 4), (4, .int .i32 0),
      (5, .int .i32 2), (6, .int .i32 0), (7, .bool false), (8, .struct [])]
  refine ⟨[(1, .int .i32 3), (2, .int .i32 14), (3, .int .i32 14), (8, .struct inner)], ?_, ?_, ?_⟩
  · exact FieldsWire.i32 0x15 6 1 (by decide) <|
      FieldsWire.i32 0x15 28 1 (by decide) <|
      FieldsWire.i32 0x15 28 1 (by decide) <|
      FieldsWire.struct (rest := [0]) 0x5c 5 (by decide)
        (FieldsWire.i32 0x15 8 1 (by decide) <|
          FieldsWire.i32 0x15 2 1 (by decide) <|
          FieldsWire.i32 0x15 8 1 (by decide) <|
          FieldsWire.i32 0x15 0 1 (by decide) <|
          FieldsWire.i32 0x15 4 1 (by decide) <|
          FieldsWire.i32 0x15 0 1 (by decide) <|
          FieldsWire.bool 0x12 1 false (by decide) <|
          FieldsWire.struct (payload := [0]) (rest := [0]) 0x1c 1 (by decide)
            (.stop 0) (.stop 8)) (.stop 8)
  · simp [Fits, Value.Fits, FieldsFit, inner]
  · refine ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, inner, _, rfl, rfl, ?_⟩
    exact ⟨rfl, rfl, rfl, by decide, rfl, rfl, rfl, .inr rfl, by decide⟩

private theorem framed (tail : List UInt8) (width : UInt8) :
    DictionaryFrames limits.page (source tail width) ⟨4, 93⟩ dict.frame [a.frame, b.frame] := by
  refine ⟨?_, by decide, ⟨by decide, rfl, by decide, rfl, rfl, by decide⟩, ?_, by decide, ?_⟩
  · simp [source, V2.Examples.source, V2.Examples.dataHeader, V2.Examples.dictionaryHeader, plainHeader]
  · simp only [sourceSlice, source, V2.Examples.source, Bytes.toList_ofList]
    exact headers.1
  · refine .cons ⟨⟨by decide, rfl, by decide, rfl, rfl, by decide⟩, ?_, by decide⟩
      (.cons ⟨⟨by decide, rfl, by decide, rfl, rfl, by decide⟩, ?_, by decide⟩ (.nil 93))
    all_goals simp only [sourceSlice, source, V2.Examples.source, Bytes.toList_ofList]
    · exact headers.2
    · exact plain

private theorem payload (tail : List UInt8) (f : Page.Frame) :
    (body (source tail) f).toList = sourceSlice (source tail) f.payload.start f.payload.stop := by
  simp [body, Footer.fileBytes, Bytes.toList, ByteArray.data_extract, Array.toList_extract,
    List.extract_eq_take_drop, sourceSlice]

private theorem witnessed (tail : List UInt8) :
    ColumnWire limits (source tail) 93 ⟨"x", .optional⟩ 8 column ⟨4, 93⟩ dict [.indexed a, .plain b] := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide, rfl, rfl, rfl, framed tail 1,
    ⟨some false, rfl⟩, ?_, by simp, by decide, by decide, by decide⟩, ?_, rfl, ?_⟩
  · refine ⟨[[7, 0, 0, 0], [252, 255, 255, 255]], ?_, .cons ?_ (.cons ?_ .nil)⟩
    · rw [payload]; simp only [sourceSlice, source, V2.Examples.source, Bytes.toList_ofList]; rfl
    all_goals unfold FlatColumn.Expanded.Int32Word; decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    constructor
    · refine ⟨rfl, ?_, ⟨[1, 0, 1, 1], ?_, rfl⟩, by decide, ?_, by decide +kernel⟩
      · rw [payload]; simp only [sourceSlice, source, V2.Examples.source, Bytes.toList_ofList]; rfl
      · exact packed (n := 4) (byte := 13) (by decide) (by decide) (by decide +kernel)
      · exact packed (n := 3) (byte := 2) (by decide) (by decide) (by decide +kernel)
    · refine ⟨rfl, ?_, ⟨[1, 1, 0, 1], ?_, rfl⟩, ?_⟩
      · rw [payload]; simp only [sourceSlice, source, V2.Examples.source, Bytes.toList_ofList]; rfl
      · exact packed (n := 4) (byte := 11) (by decide) (by decide) (by decide +kernel)
      · refine ⟨[[248, 255, 255, 255], [9, 0, 0, 0], [0, 0, 0, 0]], rfl,
          .cons ?_ (.cons ?_ (.cons ?_ .nil))⟩
        all_goals unfold FlatColumn.Expanded.Int32Word; decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    constructor <;> constructor <;> decide +kernel

public theorem scan (tail : List UInt8) :
    (∃ d i p, ColumnWire limits (source tail) 93 ⟨"x", .optional⟩ 8 column ⟨4, 93⟩ d [.indexed i, .plain p] ∧
      d.entries = #[7, -4] ∧ i.indices = [0, 1, 0] ∧ p.words.length = 12 ∧ i.slots ++ p.slots = slots) ∧
    DictionaryChunk.scanColumn limits (source tail) 93 ⟨"x", .optional⟩ 8 column = .ok slots :=
  ⟨⟨dict, a, b, witnessed tail, rfl, rfl, rfl, rfl⟩, scanColumn_wire (witnessed tail)⟩

public theorem bad_width :
    DictionaryChunk.scanColumn limits (source [] 33) 93 ⟨"x", .optional⟩ 8 column =
      .error (.dictionaryPage (.hybrid .invalidWidth)) := by
  simp only [DictionaryChunk.scanColumn, Internal.scanColumnCore, Internal.readCore,
    show Page.columnSpan 93 column = some ⟨4, 93⟩ from rfl, readChunk_dictionary (framed [] 33)]
  rfl

end Silmaril.Proofs.Formats.Parquet.DictionaryChunk.V2.Fallback.Oracle
