module

public import Silmaril.Formats.Parquet.DictionaryChunk.V2.ExampleBytes
import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Thms
import Silmaril.Formats.Parquet.DictionaryChunk.V2.Thms
import Silmaril.Formats.ThriftCompact.Wire.Thms

namespace Silmaril.Proofs.Formats.Parquet.DictionaryChunk.V2.Oracle

open Silmaril.Formats Silmaril.Formats.Parquet
open DictionaryChunk DictionaryChunk.V2 DictionaryChunk.V2.Examples
open Page.HeaderWire ThriftCompact.Wire

private def dict : Dictionary :=
  ⟨⟨⟨8, 8, none, .dictionary ⟨2, 0, some false⟩⟩, ⟨4, 18⟩, ⟨18, 26⟩⟩, #[7, -4]⟩

private def header : Page.Header := ⟨5, 5, none, .dataV2 ⟨4, 1, 4, 8, 2, 0, false⟩⟩

private def a : Block :=
  ⟨⟨header, ⟨26, 50⟩, ⟨50, 55⟩⟩, false, .ofList [3, 13], 1, [3, 2], [0, 1, 0],
    [some 7, none, some (-4), some 7]⟩

private def b : Block :=
  ⟨⟨header, ⟨55, 79⟩, ⟨79, 84⟩⟩, false, .ofList [3, 11], 1, [3, 5], [1, 0, 1],
    [some (-4), some 7, none, some (-4)]⟩

private theorem leading : DictionaryWire {} dictionaryHeader dict.frame.value := by
  let inner : List (Int × Value) := [(1, .int .i32 2), (2, .int .i32 0), (3, .bool false)]
  refine ⟨inner, 2, some false, ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩
  · exact FieldsWire.i32 0x15 4 1 (by decide) <|
      FieldsWire.i32 0x15 16 1 (by decide) <|
      FieldsWire.i32 0x15 16 1 (by decide) <|
      FieldsWire.struct (rest := [0]) 0x4c 4 (by decide)
        (FieldsWire.i32 0x15 4 1 (by decide) <|
          FieldsWire.i32 0x15 0 1 (by decide) <|
          FieldsWire.bool 0x12 1 false (by decide) (.stop 3)) (.stop 7)
  · simp [Fits, Value.Fits, FieldsFit, inner]

private theorem data : HeaderV2Wire {} dataHeader header := by
  let inner : List (Int × Value) :=
    [(1, .int .i32 4), (2, .int .i32 1), (3, .int .i32 4), (4, .int .i32 8),
      (5, .int .i32 2), (6, .int .i32 0), (7, .bool false), (8, .struct [])]
  refine ⟨[(1, .int .i32 3), (2, .int .i32 5), (3, .int .i32 5), (8, .struct inner)], ?_, ?_, ?_⟩
  · exact FieldsWire.i32 0x15 6 1 (by decide) <|
      FieldsWire.i32 0x15 10 1 (by decide) <|
      FieldsWire.i32 0x15 10 1 (by decide) <|
      FieldsWire.struct (rest := [0]) 0x5c 5 (by decide)
        (FieldsWire.i32 0x15 8 1 (by decide) <|
          FieldsWire.i32 0x15 2 1 (by decide) <|
          FieldsWire.i32 0x15 8 1 (by decide) <|
          FieldsWire.i32 0x15 16 1 (by decide) <|
          FieldsWire.i32 0x15 4 1 (by decide) <|
          FieldsWire.i32 0x15 0 1 (by decide) <|
          FieldsWire.bool 0x12 1 false (by decide) <|
          FieldsWire.struct (payload := [0]) (rest := [0]) 0x1c 1 (by decide)
            (.stop 0) (.stop 8)) (.stop 8)
  · simp [Fits, Value.Fits, FieldsFit, inner]
  · refine ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, inner, _, rfl, rfl, ?_⟩
    exact ⟨rfl, rfl, rfl, by decide, rfl, rfl, rfl, .inr rfl, by decide⟩

/-- The same dictionary and first data headers occur in other V2 chunks. -/
public theorem headers :
    DictionaryWire {} dictionaryHeader ⟨8, 8, none, .dictionary ⟨2, 0, some false⟩⟩ ∧
    HeaderV2Wire {} dataHeader ⟨5, 5, none, .dataV2 ⟨4, 1, 4, 8, 2, 0, false⟩⟩ :=
  ⟨leading, data⟩

private theorem framed (u v w : UInt8) (tail : List UInt8) :
    let input := Bytes.ofList ((source []).toList.take 81 ++ [u, v, w] ++ tail)
    DictionaryFrames limits.page input ⟨4, 84⟩ dict.frame [a.frame, b.frame] := by
  refine ⟨?_, by decide, ⟨by decide, rfl, by decide, rfl, rfl, by decide⟩, ?_, by decide, ?_⟩
  · simp [source, dataHeader, dictionaryHeader]
  · simp only [sourceSlice, source, Bytes.toList_ofList]
    exact leading
  · refine .cons ⟨⟨by decide, rfl, by decide, rfl, rfl, by decide⟩, ?_, by decide⟩
      (.cons ⟨⟨by decide, rfl, by decide, rfl, rfl, by decide⟩, ?_, by decide⟩ (.nil 84))
    all_goals simp only [sourceSlice, source, Bytes.toList_ofList]; exact data

private theorem payload (tail : List UInt8) (f : Page.Frame) :
    (body (source tail) f).toList = sourceSlice (source tail) f.payload.start f.payload.stop := by
  simp [body, Footer.fileBytes, Bytes.toList, ByteArray.data_extract, Array.toList_extract,
    List.extract_eq_take_drop, sourceSlice]

public theorem packed {n : Nat} {byte : UInt8} {xs : List Nat} (pos : 0 < n) (small : n ≤ 8)
    (values : ((Hybrid.Run.packed 1 [byte]).values 1).take n = xs) :
    Hybrid.Wire 1 n [3, byte] xs := by
  let run := Hybrid.Run.packed 1 [byte]
  have valid : run.Valid 1 := by simp [Hybrid.Run.Valid, run, Hybrid.Run.size, Hybrid.runLimit]
  have fits : run.Fits n := by change 8 ≤ n + 7; omega
  have rest : Hybrid.Wire 1 (n - run.size) [] [] := by
    rw [show n - run.size = 0 from Nat.sub_eq_zero_of_le small]
    exact .empty
  have wire := Hybrid.Wire.next pos valid fits rest
  simpa [run, Hybrid.Run.wire, show Hybrid.uleb 3 = [3] by decide +kernel, values] using wire

private theorem pages (tail : List UInt8) : ∀ p ∈ [a, b], p.Wire (source tail) .optional dict.entries := by
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  constructor
  · refine ⟨rfl, ?_, ⟨[1, 0, 1, 1], ?_, rfl⟩, by decide, ?_, by decide +kernel⟩
    · rw [payload]; simp only [sourceSlice, source, Bytes.toList_ofList]; rfl
    · exact packed (n := 4) (byte := 13) (by decide) (by decide) (by decide +kernel)
    · exact packed (n := 3) (byte := 2) (by decide) (by decide) (by decide +kernel)
  · refine ⟨rfl, ?_, ⟨[1, 1, 0, 1], ?_, rfl⟩, by decide, ?_, by decide +kernel⟩
    · rw [payload]; simp only [sourceSlice, source, Bytes.toList_ofList]; rfl
    · exact packed (n := 4) (byte := 11) (by decide) (by decide) (by decide +kernel)
    · exact packed (n := 3) (byte := 5) (by decide) (by decide) (by decide +kernel)

private theorem witnessed (tail : List UInt8) :
    ColumnWire limits (source tail) 84 ⟨"x", .optional⟩ 8 column ⟨4, 84⟩ dict [a, b] := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide, rfl, rfl, rfl, framed 1 3 5 tail,
    ⟨some false, rfl⟩, ?_, by simp, pages tail, rfl, by decide, by decide, by decide, ?_⟩
  · refine ⟨[[7, 0, 0, 0], [252, 255, 255, 255]], ?_, .cons ?_ (.cons ?_ .nil)⟩
    · rw [payload]; simp only [sourceSlice, source, Bytes.toList_ofList]; rfl
    all_goals unfold FlatColumn.Expanded.Int32Word; decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    constructor <;> constructor <;> decide +kernel

public theorem scan (tail : List UInt8) :
    (∃ d bs, ColumnWire limits (source tail) 84 ⟨"x", .optional⟩ 8 column ⟨4, 84⟩ d bs ∧
      d.entries = #[7, -4] ∧ bs.map Block.indices = [[0, 1, 0], [1, 0, 1]] ∧
      bs.flatMap Block.slots = slots) ∧
    DictionaryChunk.scanColumn limits (source tail) 84 ⟨"x", .optional⟩ 8 column = .ok slots :=
  ⟨⟨dict, [a, b], witnessed tail, rfl, rfl, rfl⟩, scanColumn_wire (witnessed tail)⟩

private theorem badFrames (u v w : UInt8) :
    let bad := Bytes.ofList ((source []).toList.take 81 ++ [u, v, w])
    Page.readChunk limits.page bad ⟨4, 84⟩ = .ok [dict.frame, a.frame, b.frame] :=
  readChunk_dictionary (framed u v w [])

public theorem past_end :
    let bad := Bytes.ofList ((source []).toList.take 81 ++ [2, 6, 2])
    DictionaryChunk.scanColumn limits bad 84 ⟨"x", .optional⟩ 8 column =
      .error (.dictionaryPage (.outOfBounds 2)) := by
  simp only [DictionaryChunk.scanColumn, Internal.scanColumnCore, Internal.readCore,
    show Page.columnSpan 84 column = some ⟨4, 84⟩ from rfl, badFrames]
  rfl

public theorem trailing :
    let bad := Bytes.ofList ((source []).toList.take 81 ++ [0, 6, 0])
    DictionaryChunk.scanColumn limits bad 84 ⟨"x", .optional⟩ 8 column =
      .error (.dictionaryPage (.hybrid .trailingBytes)) := by
  simp only [DictionaryChunk.scanColumn, Internal.scanColumnCore, Internal.readCore,
    show Page.columnSpan 84 column = some ⟨4, 84⟩ from rfl, badFrames]
  rfl

end Silmaril.Proofs.Formats.Parquet.DictionaryChunk.V2.Oracle
