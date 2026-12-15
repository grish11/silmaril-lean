module

public import Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Int64.Thms
public import Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Int64.ExampleBytes
import all Silmaril.Formats.Parquet.FlatColumn.Defs
import Silmaril.Formats.ThriftCompact.Wire.Thms
import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Thms
import Silmaril.Prelude.Bytes.Digits.Thms

namespace Silmaril.Proofs.Formats.Parquet.ByteStreamSplitPage.V2Int64

open Silmaril.Formats Silmaril.Formats.Parquet
open ByteStreamSplitPage.V2Int64 ByteStreamSplitPage.V2Int64.Examples
open Page.HeaderWire ThriftCompact.Wire

private theorem compact (opt : Bool) (v : Variant) : HeaderV2Wire {} (header opt v) (frame opt v).value := by
  let inner : List (Int × Value) :=
    [(1, .int .i32 (rows opt)), (2, .int .i32 (nulls opt v)), (3, .int .i32 (rows opt)), (4, .int .i32 9),
     (5, .int .i32 (definitions opt v).length), (6, .int .i32 0), (7, .bool false), (8, .struct [])]
  let code := UInt8.ofNat (2 * size opt v)
  refine ⟨[(1, .int .i32 3), (2, .int .i32 (size opt v)), (3, .int .i32 (size opt v)), (8, .struct inner)], ?_, ?_, ?_⟩
  · exact FieldsWire.i32 0x15 6 1 (by decide) <|
      FieldsWire.i32 0x15 code 1 (by cases opt <;> cases v <;> decide) <|
      FieldsWire.i32 0x15 code 1 (by cases opt <;> cases v <;> decide) <|
      FieldsWire.struct (rest := [0]) 0x5c 5 (by decide)
        (FieldsWire.i32 0x15 (if opt then 10 else 8) 1 (by cases opt <;> decide) <|
          FieldsWire.i32 0x15 (UInt8.ofNat (2 * nulls opt v)) 1 (by cases opt <;> cases v <;> decide) <|
          FieldsWire.i32 0x15 (if opt then 10 else 8) 1 (by cases opt <;> decide) <|
          FieldsWire.i32 0x15 18 1 (by decide) <|
          FieldsWire.i32 0x15 (UInt8.ofNat (2 * (definitions opt v).length)) 1 (by cases opt <;> cases v <;> decide) <|
          FieldsWire.i32 0x15 0 1 (by decide) <|
          FieldsWire.bool 0x12 1 false (by decide) <|
          FieldsWire.struct (payload := [0]) (rest := [0]) 0x1c 1 (by decide)
            (.stop 0) (.stop 8)) (.stop 8)
  · simp [Fits, Value.Fits, FieldsFit, inner]
  · refine ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, inner, _, rfl, rfl, ?_⟩
    exact ⟨rfl, rfl, rfl, by cases opt <;> cases v <;> decide, rfl, rfl, rfl, .inr rfl, by cases opt <;> cases v <;> decide⟩

private theorem framed (tail : List UInt8) (opt : Bool) (v : Variant) :
    ChunkFrames framing (source tail opt v) (span opt v) [frame opt v] := by
  refine ⟨by simp [span]; omega, ?_, by simp [framing], .cons ⟨?_, ?_, ?_⟩ (.nil _)⟩
  · simp [span, source, size, header]; omega
  · constructor <;> simp [frame, span]
  · simp only [sourceSlice, source, Bytes.toList_ofList]
    exact compact opt v
  · simp [framing, frame, span]

private theorem levels : Hybrid.Wire 1 5 [3, 29] [1, 0, 1, 1, 1] := by
  let run := Hybrid.Run.packed 1 [29]
  have valid : run.Valid 1 := by simp [Hybrid.Run.Valid, run, Hybrid.Run.size, Hybrid.runLimit]
  have fits : run.Fits 5 := by decide
  have values : (run.values 1).take 5 = [1, 0, 1, 1, 1] := by decide +kernel
  have wire : run.wire 1 = [3, 29] := by decide +kernel
  simpa only [wire, values, List.append_nil] using
    Hybrid.Wire.next (by decide : 0 < 5) valid fits (.empty : Hybrid.Wire 1 (5 - run.size) [] [])

private theorem absent : Hybrid.Wire 1 5 [10, 0] [0, 0, 0, 0, 0] := by
  let run := Hybrid.Run.repeated 5 0
  have valid : run.Valid 1 := by simp [Hybrid.Run.Valid, run, Hybrid.Run.size, Hybrid.runLimit]
  have fits : run.Fits 5 := by decide
  have values : (run.values 1).take 5 = [0, 0, 0, 0, 0] := by decide +kernel
  have wire : run.wire 1 = [10, 0] := by decide +kernel
  simpa only [wire, values, List.append_nil] using
    Hybrid.Wire.next (by decide : 0 < 5) valid fits (.empty : Hybrid.Wire 1 (5 - run.size) [] [])

private theorem sections (tail : List UInt8) (opt : Bool) (v : Variant) :
    ByteStreamSplitPage.V2Float.Sections (limits opt v).page (layout opt) (source tail opt v)
      (frame opt v) ((expected opt v).map Option.isSome) (raw v) := by
  refine ⟨.ofList (definitions opt v), if opt then .optional else .required, false, ?_, ?_, ?_, ?_, ?_⟩
  · cases opt <;> cases v <;> rfl
  · simp only [FlatColumn.frameBody, Footer.fileBytes, Bytes.toList, ByteArray.data_extract,
      Array.toList_extract, List.extract_eq_take_drop]
    change sourceSlice (source tail opt v) 28 (28 + size opt v) = _
    simp only [sourceSlice, source, Bytes.toList_ofList]
    cases opt <;> cases v <;> rfl
  · cases opt <;> rfl
  · cases opt
    · exact ⟨rfl, rfl⟩
    · cases v
      case empty => exact ⟨_, absent, rfl⟩
      all_goals exact ⟨_, levels, rfl⟩
  · cases opt <;> cases v <;> decide

private theorem laneOrder : Lanes octets ((slots false).filterMap id) := by
  let words := (((slots false).filterMap id).map Int64.toUInt64).map Plain.writeUInt64Word
  have index : ∀ i : Fin 4, ∀ j : Fin 8, words[i.val][j.val]? = octets[j.val * 4 + i.val]? := by
    decide +kernel
  refine ⟨by decide, List.length_map .., ?_, ?_⟩
  · intro i hi
    rw [List.getElem_map, Plain.writeUInt64Word, KBytes.length_unpack]
  · intro i hi j hj
    rw [Bytes.toList_ofList]
    exact index ⟨i, hi⟩ ⟨j, hj⟩

public theorem original (tail : List UInt8) (opt : Bool) :
    let s := source tail opt .original
    let f := frame opt .original
    ChunkFrames framing s (span opt .original) [f] ∧
    FrameSlots (limits opt .original) (layout opt) s f (slots opt) ∧
    Page.readChunk framing s (span opt .original) = .ok [f] ∧
    ∃ a, FlatColumn.pageParameters (layout opt) 0 f.value = some a ∧
      ByteStreamSplitPage.decode (leaf opt) .int64 a (limits opt .original) (FlatColumn.frameBody s f) =
        .ok ⟨.int64, slots opt⟩ := by
  have chain := framed tail opt .original
  have w : FrameSlots (limits opt .original) (layout opt) (source tail opt .original)
      (frame opt .original) (slots opt) := by
    refine ⟨⟨octets, by cases opt <;> exact sections tail _ .original, ?_⟩, ?_, ?_, ?_⟩
    · cases opt <;> exact laneOrder
    all_goals cases opt <;> decide
  exact ⟨chain, w, Page.HeaderWire.readChunk_wire chain, (decode_wire (leaf := leaf opt) rfl rfl w).2⟩

public theorem short_budget (tail : List UInt8) (opt : Bool) :
    let f := frame opt .original
    ∃ a, FlatColumn.pageParameters (layout opt) 0 f.value = some a ∧
      ByteStreamSplitPage.decode (leaf opt) .int64 a { limits opt .original with scalars.bytes := 31 }
        (FlatColumn.frameBody (source tail opt .original) f) = .error (.scalar .byteLimit) := by
  exact short_bytes (leaf := leaf opt) rfl rfl (original tail opt).2.1 (by cases opt <;> decide)

public theorem malformed (tail : List UInt8) (opt extra : Bool) :
    let v := if extra then Variant.extra else .short
    let s := source tail opt v
    let f := frame opt v
    ChunkFrames framing s (span opt v) [f] ∧ Page.readChunk framing s (span opt v) = .ok [f] ∧
    ∃ a, FlatColumn.pageParameters (layout opt) 0 f.value = some a ∧
      ByteStreamSplitPage.decode (leaf opt) .int64 a (limits opt v) (FlatColumn.frameBody s f) =
        .error (.scalar (if extra then .trailingBytes else .truncated)) := by
  let v := if extra then Variant.extra else .short
  have chain := framed tail opt v
  refine ⟨chain, Page.HeaderWire.readChunk_wire chain, ?_⟩
  have failed := wrong_extent (leaf := leaf opt) (l := limits opt v) rfl rfl (sections tail opt v)
    (Nat.le_refl _) (by cases opt <;> cases extra <;> decide) (Nat.le_refl _)
    (by cases opt <;> cases extra <;> decide)
  cases opt <;> cases extra <;> exact failed

public theorem all_null (tail : List UInt8) :
    let s := source tail true .empty
    let f := frame true .empty
    let l := limits true .empty
    ChunkFrames framing s (span true .empty) [f] ∧
      FrameSlots l .optional s f (List.replicate 5 none) ∧
      Page.readChunk framing s (span true .empty) = .ok [f] ∧
      ∃ a, FlatColumn.pageParameters .optional 0 f.value = some a ∧
        ByteStreamSplitPage.decode (leaf true) .int64 a l (FlatColumn.frameBody s f) =
          .ok ⟨.int64, List.replicate 5 none⟩ := by
  intro s f l
  have chain := framed tail true .empty
  have lanes : Lanes [] [] := ⟨rfl, rfl, by simp, by simp⟩
  have w : FrameSlots l .optional s f (List.replicate 5 none) :=
    ⟨⟨[], sections tail true .empty, lanes⟩, by decide, by decide, by decide⟩
  exact ⟨chain, w, Page.HeaderWire.readChunk_wire chain, (decode_wire (leaf := leaf true) rfl rfl w).2⟩

public theorem missing_required (tail : List UInt8) :
    let s := source tail false .empty
    let f := frame false .empty
    ChunkFrames framing s (span false .empty) [f] ∧ Page.readChunk framing s (span false .empty) = .ok [f] ∧
      ∃ a, FlatColumn.pageParameters .required 0 f.value = some a ∧
        ByteStreamSplitPage.decode (leaf false) .int64 a (limits false .empty) (FlatColumn.frameBody s f) =
          .error (.scalar .truncated) := by
  have chain := framed tail false .empty
  exact ⟨chain, Page.HeaderWire.readChunk_wire chain,
    wrong_extent (leaf := leaf false) (l := limits false .empty) rfl rfl (sections tail false .empty)
      (by decide) (by decide) (by decide) (by decide)⟩

end Silmaril.Proofs.Formats.Parquet.ByteStreamSplitPage.V2Int64
