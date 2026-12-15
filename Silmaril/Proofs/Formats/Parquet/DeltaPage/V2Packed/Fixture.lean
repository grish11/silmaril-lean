module

public import Silmaril.Formats.Parquet.DeltaPage.V2Packed.Thms
public import Silmaril.Formats.Parquet.DeltaPage.V2Packed.ExampleBytes
import all Silmaril.Formats.Parquet.FlatColumn.Defs
import Silmaril.Formats.ThriftCompact.Wire.Thms
import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Thms

namespace Silmaril.Proofs.Formats.Parquet.DeltaPage.V2Packed

open Silmaril.Formats Silmaril.Formats.Parquet
open DeltaPage.V2Packed DeltaPage.V2Packed.Examples
open Page.HeaderWire ThriftCompact.Wire

private theorem compact : HeaderV2Wire {} header frame.value := by
  let inner : List (Int × Value) :=
    [(1, .int .i32 6), (2, .int .i32 2), (3, .int .i32 6), (4, .int .i32 5),
     (5, .int .i32 2), (6, .int .i32 0), (7, .bool false), (8, .struct [])]
  refine ⟨[(1, .int .i32 3), (2, .int .i32 24), (3, .int .i32 24), (8, .struct inner)], ?_, ?_, ?_⟩
  · exact FieldsWire.i32 0x15 6 1 (by decide) <|
      FieldsWire.i32 0x15 48 1 (by decide) <|
      FieldsWire.i32 0x15 48 1 (by decide) <|
      FieldsWire.struct (rest := [0]) 0x5c 5 (by decide)
        (FieldsWire.i32 0x15 12 1 (by decide) <|
          FieldsWire.i32 0x15 4 1 (by decide) <|
          FieldsWire.i32 0x15 12 1 (by decide) <|
          FieldsWire.i32 0x15 10 1 (by decide) <|
          FieldsWire.i32 0x15 4 1 (by decide) <|
          FieldsWire.i32 0x15 0 1 (by decide) <|
          FieldsWire.bool 0x12 1 false (by decide) <|
          FieldsWire.struct (payload := [0]) (rest := [0]) 0x1c 1 (by decide)
            (.stop 0) (.stop 8)) (.stop 8)
  · simp [Fits, Value.Fits, FieldsFit, inner]
  · refine ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, inner, _, rfl, rfl, ?_⟩
    exact ⟨rfl, rfl, rfl, by decide, rfl, rfl, rfl, .inr rfl, by decide⟩

private theorem framed (tail : List UInt8) (a u : UInt8) :
    ChunkFrames framing (source tail a u) ⟨4, 52⟩ [frame] := by
  refine ⟨by decide, ?_, by decide, .cons ⟨?_, ?_, by decide⟩ (.nil 52)⟩
  · simp [source, header, raw]
  · constructor <;> decide
  · simp only [sourceSlice, source, Bytes.toList_ofList]
    exact compact

private theorem levels : Hybrid.Wire 1 6 [3, 45] [1, 0, 1, 1, 0, 1] := by
  let run := Hybrid.Run.packed 1 [45]
  have valid : run.Valid 1 := by simp [Hybrid.Run.Valid, run, Hybrid.Run.size, Hybrid.runLimit]
  have fits : run.Fits 6 := by decide
  have values : (run.values 1).take 6 = [1, 0, 1, 1, 0, 1] := by decide +kernel
  have wire : run.wire 1 = [3, 45] := by decide +kernel
  simpa only [wire, values, List.append_nil] using
    Hybrid.Wire.next (by decide : 0 < 6) valid fits (.empty : Hybrid.Wire 1 (6 - run.size) [] [])

private theorem sections (tail : List UInt8) (a u : UInt8) :
    Sections limits.page .optional (source tail a u) frame (slots.map Option.isSome) (raw a u) := by
  refine ⟨.ofList [3, 45], .optional, false, rfl, ?_, rfl, ⟨_, levels, rfl⟩, ?_⟩
  · simp only [FlatColumn.frameBody, Footer.fileBytes, Bytes.toList, ByteArray.data_extract,
      Array.toList_extract, List.extract_eq_take_drop]
    change sourceSlice (source tail a u) 28 52 = _
    simp only [sourceSlice, source, Bytes.toList_ofList]
    rfl
  · change 24 < 2^31 ∧ 24 ≤ 24 ∧ 24 ≤ 24 ∧ 6 < Hybrid.runLimit ∧ 6 ≤ 6 ∧ 2 ≤ 2
    decide

private def stream (u : UInt8) : DeltaBinaryPacked.Stream :=
  ⟨⟨256, 4, 4, 8589934591⟩, [⟨3, 3, [⟨1, [2, 0, 0, 0, 0, 0, 0, 0]⟩], [u, 0, 0]⟩]⟩

private theorem witnessed (tail : List UInt8) (u : UInt8) :
    FrameSlots .int64 limits .optional (source tail 1 u) frame slots := by
  have wire : (stream u).wire = raw 1 u := by
    simp only [DeltaBinaryPacked.Stream.wire, stream, DeltaBinaryPacked.Header.wire, List.flatMap_cons,
      DeltaBinaryPacked.Block.wire, show Hybrid.uleb 256 = [128, 2] by decide +kernel,
      show Hybrid.uleb 8589934591 = [255, 255, 255, 255, 31] by decide +kernel,
      show Hybrid.uleb 4 = [4] by decide +kernel, show Hybrid.uleb 3 = [3] by decide +kernel]
    rfl
  refine ⟨stream u, wire.symm ▸ sections tail 1 u, ?_, ?_, ?_⟩
  · rw [wire]; exact Nat.le_refl 22
  · refine ⟨by decide, ?_, ?_, ?_, Nat.le_refl 1⟩
    · change (stream 0).header.Valid limits.binaryPacked 4
      unfold DeltaBinaryPacked.Header.Valid
      decide +kernel
    · change (stream 0).header.CodesFit .int64
      unfold DeltaBinaryPacked.Header.CodesFit
      decide +kernel
    · refine .use (by decide : 0 < 3) rfl (by decide : 3 < 2^64) rfl ?_ .done
      rw [show (stream u).header.miniblockSize = 64 by change 256 / 4 = 64; decide]
      exact .use (by decide : 0 < 3) (by decide) (by decide) .done
  · change slots.filterMap id = (stream 0).reconstruct .int64
    have ds : (stream 0).deltas = [-2, -1, -2] := by decide +kernel
    simp only [DeltaBinaryPacked.Stream.reconstruct, ds, List.scanl_cons, List.scanl_nil]
    decide +kernel

public theorem original (tail : List UInt8) (unused : UInt8) :
    let s := source tail 1 unused
    ChunkFrames framing s ⟨4, 52⟩ [frame] ∧ FrameSlots .int64 limits .optional s frame slots ∧
    Page.readChunk framing s ⟨4, 52⟩ = .ok [frame] ∧
    ∃ a, FlatColumn.pageParameters .optional 0 frame.value = some a ∧
      DeltaPage.decode (.signed .int64) a limits (FlatColumn.frameBody s frame) = .ok slots := by
  have chain := framed tail 1 unused
  have w := witnessed tail unused
  obtain ⟨read, _, pages⟩ := DeltaPage.V2Packed.readChunk_wire chain (.cons w .nil)
  cases pages with
  | cons success _ => exact ⟨chain, w, read, success⟩

public theorem bad_width (tail : List UInt8) :
    let s := source tail 65 0
    Page.readChunk framing s ⟨4, 52⟩ = .ok [frame] ∧
    ∃ a, FlatColumn.pageParameters .optional 0 frame.value = some a ∧
      DeltaPage.decode (.signed .int64) a limits (FlatColumn.frameBody s frame) =
        .error (.binaryPacked .invalidWidth) := by
  obtain ⟨a, params, tag, prep⟩ := prepared (sections tail 65 0)
  refine ⟨Page.HeaderWire.readChunk_wire (framed tail 65 0), a, params, ?_⟩
  have scalar : DeltaBinaryPacked.parse .int64 limits.binaryPacked 4 (.ofList (raw 65 0)) =
      .error .invalidWidth := by
    simp only [DeltaBinaryPacked.parse, DeltaBinaryPacked.parsePrefix, Bytes.toList_ofList, Bytes.length_ofList]
    rfl
  have count : (slots.map Option.isSome).count true = 4 := by decide +kernel
  simp [DeltaPage.decode, tag, DeltaPage.Encoding.ofId?, DeltaPage.Encoding.id, prep, DeltaPage.Encoding.read,
    count, DeltaBinaryPacked.decode, scalar, Except.mapError, Except.map, bind, Except.bind]

end Silmaril.Proofs.Formats.Parquet.DeltaPage.V2Packed
