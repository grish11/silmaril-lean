module

public import Silmaril.Formats.Parquet.DeltaPage.V2Bytes.Thms
public import Silmaril.Formats.Parquet.DeltaPage.V2Bytes.ExampleBytes
import all Silmaril.Formats.Parquet.FlatColumn.Defs
import Silmaril.Formats.ThriftCompact.Wire.Thms
import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Thms

namespace Silmaril.Proofs.Formats.Parquet.DeltaPage.V2Bytes

open Silmaril.Formats Silmaril.Formats.Parquet
open DeltaPage.V2Bytes DeltaPage.V2Bytes.Examples
open Page.HeaderWire ThriftCompact.Wire

private theorem compact : HeaderV2Wire {} header frame.value := by
  let inner : List (Int × Value) :=
    [(1, .int .i32 5), (2, .int .i32 1), (3, .int .i32 5), (4, .int .i32 7),
     (5, .int .i32 2), (6, .int .i32 0), (7, .bool false), (8, .struct [])]
  refine ⟨[(1, .int .i32 3), (2, .int .i32 42), (3, .int .i32 42), (8, .struct inner)], ?_, ?_, ?_⟩
  · exact FieldsWire.i32 0x15 6 1 (by decide) <|
      FieldsWire.i32 0x15 84 1 (by decide) <|
      FieldsWire.i32 0x15 84 1 (by decide) <|
      FieldsWire.struct (rest := [0]) 0x5c 5 (by decide)
        (FieldsWire.i32 0x15 10 1 (by decide) <|
          FieldsWire.i32 0x15 2 1 (by decide) <|
          FieldsWire.i32 0x15 10 1 (by decide) <|
          FieldsWire.i32 0x15 14 1 (by decide) <|
          FieldsWire.i32 0x15 4 1 (by decide) <|
          FieldsWire.i32 0x15 0 1 (by decide) <|
          FieldsWire.bool 0x12 1 false (by decide) <|
          FieldsWire.struct (payload := [0]) (rest := [0]) 0x1c 1 (by decide)
            (.stop 0) (.stop 8)) (.stop 8)
  · simp [Fits, Value.Fits, FieldsFit, inner]
  · refine ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, inner, _, rfl, rfl, ?_⟩
    exact ⟨rfl, rfl, rfl, by decide, rfl, rfl, rfl, .inr rfl, by decide⟩

private theorem framed (tail : List UInt8) (a : UInt8) :
    ChunkFrames framing (source tail a) ⟨4, 70⟩ [frame] := by
  refine ⟨by decide, ?_, by decide, .cons ⟨?_, ?_, by decide⟩ (.nil 70)⟩
  · simp [source, header, raw]
  · constructor <;> decide
  · simp only [sourceSlice, source, Bytes.toList_ofList]
    exact compact

private theorem levels : Hybrid.Wire 1 5 [3, 29] [1, 0, 1, 1, 1] := by
  let run := Hybrid.Run.packed 1 [29]
  have valid : run.Valid 1 := by simp [Hybrid.Run.Valid, run, Hybrid.Run.size, Hybrid.runLimit]
  have fits : run.Fits 5 := by decide
  have values : (run.values 1).take 5 = [1, 0, 1, 1, 1] := by decide +kernel
  have wire : run.wire 1 = [3, 29] := by decide +kernel
  simpa only [wire, values, List.append_nil] using
    Hybrid.Wire.next (by decide : 0 < 5) valid fits (.empty : Hybrid.Wire 1 (5 - run.size) [] [])

private theorem sections (tail : List UInt8) (a : UInt8) :
    Sections limits.page .optional (source tail a) frame (slots.map Option.isSome) (raw a) := by
  refine ⟨.ofList [3, 29], .optional, false, rfl, ?_, rfl, ⟨_, levels, rfl⟩, ?_⟩
  · simp only [FlatColumn.frameBody, Footer.fileBytes, Bytes.toList, ByteArray.data_extract,
      Array.toList_extract, List.extract_eq_take_drop]
    change sourceSlice (source tail a) 28 70 = _
    simp only [sourceSlice, source, Bytes.toList_ofList]
    rfl
  · change 42 < 2^31 ∧ 42 ≤ 42 ∧ 42 ≤ 42 ∧ 5 < Hybrid.runLimit ∧ 5 ≤ 5 ∧ 2 ≤ 2
    decide

private def stream (first : Nat) (residual : UInt8) : DeltaBinaryPacked.Stream :=
  ⟨⟨128, 4, 4, first⟩, [⟨1, 3, [⟨2, [residual, 0, 0, 0, 0, 0, 0, 0]⟩], [0, 0, 0]⟩]⟩

private def suffixes : List Bytes := [.ofList [255, 97], .ofList [98], .empty, .ofList [128]]

private theorem valid (first : Nat) (small : first < 2^32) (x : UInt8) (cap : Nat) :
    (stream first x).Valid .int32 ⟨cap, 4, 128, 4, 1⟩ 4 := by
  refine ⟨Nat.le_refl _, ?_, ⟨by simp [stream], by simp [stream], by simp [stream], small⟩, ?_, Nat.le_refl _⟩
  · simp [DeltaBinaryPacked.Header.Valid, DeltaBinaryPacked.Header.miniblockSize, stream]
  · refine .use (by decide : 0 < 3) rfl (by decide : 1 < 2^32) rfl ?_ .done
    rw [show (stream first x).header.miniblockSize = 32 by change 128 / 4 = 32; decide]
    exact .use (by decide : 0 < 3) (by change 2 ≤ 32; decide) rfl .done

private theorem lengths : (stream 4 32).reconstruct .int32 = [2, 1, 0, 1] := by
  have ds : (stream 4 32).deltas = [-1, -1, 1] := by decide +kernel
  simp only [DeltaBinaryPacked.Stream.reconstruct, ds, List.scanl_cons, List.scanl_nil]
  decide +kernel

private theorem prefixes : (stream 0 18).reconstruct .int32 = [0, 1, 0, 0] := by
  have ds : (stream 0 18).deltas = [1, -1, 0] := by decide +kernel
  simp only [DeltaBinaryPacked.Stream.reconstruct, ds, List.scanl_cons, List.scanl_nil]
  decide +kernel

private theorem streams (a : UInt8) (h : a = 0 ∨ a = 2) :
    DeltaByteArray.Streams limits.byteArray 4 (raw a) (stream a.toNat 18) (stream 4 32) suffixes := by
  have small : a.toNat < 2^32 := by rcases h with rfl | rfl <;> decide
  refine ⟨?_, Nat.le_refl _, ?_, valid _ small _ _, valid _ (by decide) _ _, ?_⟩
  · rcases h with rfl | rfl <;> decide +kernel
  · decide +kernel
  · rw [lengths]
    refine ⟨by decide +kernel, by decide +kernel, rfl, ?_⟩
    simp [suffixes, limits]

private theorem witnessed (tail : List UInt8) :
    FrameSlots limits .optional (source tail 0) frame slots := by
  refine ⟨raw 0, sections tail 0, stream 0 18, stream 4 32, suffixes, streams 0 (.inl rfl), ?_⟩
  rw [prefixes]
  refine .next ?_ (.next ?_ (.next ?_ (.next ?_ (.done _ _))))
  all_goals constructor <;> decide +kernel

public theorem original (tail : List UInt8) :
    let s := source tail 0
    ChunkFrames framing s ⟨4, 70⟩ [frame] ∧ FrameSlots limits .optional s frame slots ∧
    Page.readChunk framing s ⟨4, 70⟩ = .ok [frame] ∧
    ∃ a, FlatColumn.pageParameters .optional 0 frame.value = some a ∧
      DeltaPage.decode .byteArray a limits (FlatColumn.frameBody s frame) = .ok slots := by
  have chain := framed tail 0
  have w := witnessed tail
  exact ⟨chain, w, Page.HeaderWire.readChunk_wire chain, (decode_wire w).2⟩

public theorem original_column {sn : Snapshot.Checked} (b : FlatColumn.Binding sn ⟨"b", .byteArray, .optional⟩)
    {g : Footer.RowGroup} {c : Footer.ColumnChunk} {tail : List UInt8}
    (src : sn.bytes = source tail 0) (group : sn.groupAt 0 = some g)
    (leaf : g.columns[b.columnOrdinal]? = some c) (rows : g.numRows = 5)
    (descriptor : c.metadata = metadata) (bounds : Footer.ColumnBounds sn.footer.start c) :
    FlatColumn.readColumn b columnLimits policy (decodePage limits .optional) 0 = .ok slots := by
  have chunk : Chunk columnLimits limits sn.bytes .optional g c.metadata slots := by
    rw [descriptor, src]
    refine ⟨by rw [rows]; rfl, rfl, by decide, by simp [metadata], rfl, rfl, by decide, by decide,
      by rw [rows]; decide, by rw [rows]; rfl, [frame], [slots], framed tail 0,
      .cons ⟨witnessed tail, by decide⟩ .nil, rfl⟩
  exact (column b group leaf (by rw [descriptor]; rfl) (by rw [descriptor]; rfl) bounds chunk).1

public theorem bad_first (tail : List UInt8) :
    let s := source tail 2
    Page.readChunk framing s ⟨4, 70⟩ = .ok [frame] ∧
    ∃ a, FlatColumn.pageParameters .optional 0 frame.value = some a ∧
      DeltaPage.decode .byteArray a limits (FlatColumn.frameBody s frame) =
        .error (.byteArray .nonzeroFirstPrefix) := by
  obtain ⟨a, params, tag, prep⟩ := prepared (sections tail 2)
  refine ⟨Page.HeaderWire.readChunk_wire (framed tail 2), a, params, ?_⟩
  have w : DeltaByteArray.Streams limits.byteArray 4 (Bytes.ofList (raw 2)).toList
      (stream 2 18) (stream 4 32) suffixes := by
    rw [Bytes.toList_ofList]; exact streams 2 (.inr rfl)
  have scalar : DeltaByteArray.decode limits.byteArray 4 (.ofList (raw 2)) = .error .nonzeroFirstPrefix := by
    rw [(DeltaByteArray.streams_read w).2.2, DeltaByteArray.reconstruct, ite_eq_left]
    have ds : (stream 2 18).deltas = [1, -1, 0] := by decide +kernel
    simp only [DeltaBinaryPacked.Stream.reconstruct, ds, List.scanl_cons, List.scanl_nil]
    decide +kernel
  have count : (slots.map Option.isSome).count true = 4 := by decide +kernel
  simp [DeltaPage.decode, tag, DeltaPage.Encoding.ofId?, DeltaPage.Encoding.id, prep, DeltaPage.Encoding.read,
    count, scalar, Except.mapError, bind, Except.bind]

end Silmaril.Proofs.Formats.Parquet.DeltaPage.V2Bytes
