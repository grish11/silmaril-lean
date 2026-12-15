module

public import Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Float.Thms
public import Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Float.ExampleBytes
import all Silmaril.Formats.Parquet.FlatColumn.Defs
import Silmaril.Formats.ThriftCompact.Wire.Thms
import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Thms

namespace Silmaril.Proofs.Formats.Parquet.ByteStreamSplitPage.V2Float

open Silmaril.Formats Silmaril.Formats.Parquet
open ByteStreamSplitPage.V2Float ByteStreamSplitPage.V2Float.Examples
open Page.HeaderWire ThriftCompact.Wire

private theorem compact (pad : Bool) : HeaderV2Wire {} (header pad) (frame pad).value := by
  let inner : List (Int × Value) :=
    [(1, .int .i32 5), (2, .int .i32 1), (3, .int .i32 5), (4, .int .i32 9),
     (5, .int .i32 2), (6, .int .i32 0), (7, .bool false), (8, .struct [])]
  refine ⟨[(1, .int .i32 3), (2, .int .i32 (size pad)), (3, .int .i32 (size pad)), (8, .struct inner)], ?_, ?_, ?_⟩
  · exact FieldsWire.i32 0x15 6 1 (by decide) <|
      FieldsWire.i32 0x15 (if pad then 38 else 36) 1 (by cases pad <;> decide) <|
      FieldsWire.i32 0x15 (if pad then 38 else 36) 1 (by cases pad <;> decide) <|
      FieldsWire.struct (rest := [0]) 0x5c 5 (by decide)
        (FieldsWire.i32 0x15 10 1 (by decide) <|
          FieldsWire.i32 0x15 2 1 (by decide) <|
          FieldsWire.i32 0x15 10 1 (by decide) <|
          FieldsWire.i32 0x15 18 1 (by decide) <|
          FieldsWire.i32 0x15 4 1 (by decide) <|
          FieldsWire.i32 0x15 0 1 (by decide) <|
          FieldsWire.bool 0x12 1 false (by decide) <|
          FieldsWire.struct (payload := [0]) (rest := [0]) 0x1c 1 (by decide)
            (.stop 0) (.stop 8)) (.stop 8)
  · simp [Fits, Value.Fits, FieldsFit, inner]
  · refine ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, inner, _, rfl, rfl, ?_⟩
    exact ⟨rfl, rfl, rfl, by cases pad <;> decide, rfl, rfl, rfl, .inr rfl, by cases pad <;> decide⟩

private theorem framed (tail : List UInt8) (pad : Bool) :
    ChunkFrames framing (source tail pad) ⟨4, 28 + size pad⟩ [frame pad] := by
  refine ⟨by cases pad <;> decide, ?_, by simp [framing], .cons ⟨?_, ?_, ?_⟩ (.nil _)⟩
  · cases pad <;> simp [source, size, header, raw]
  · cases pad <;> constructor <;> decide
  · simp only [sourceSlice, source, Bytes.toList_ofList]
    exact compact pad
  · cases pad <;> decide

private theorem levels : Hybrid.Wire 1 5 [3, 29] [1, 0, 1, 1, 1] := by
  let run := Hybrid.Run.packed 1 [29]
  have valid : run.Valid 1 := by simp [Hybrid.Run.Valid, run, Hybrid.Run.size, Hybrid.runLimit]
  have fits : run.Fits 5 := by decide
  have values : (run.values 1).take 5 = [1, 0, 1, 1, 1] := by decide +kernel
  have wire : run.wire 1 = [3, 29] := by decide +kernel
  simpa only [wire, values, List.append_nil] using
    Hybrid.Wire.next (by decide : 0 < 5) valid fits (.empty : Hybrid.Wire 1 (5 - run.size) [] [])

private theorem sections (tail : List UInt8) (pad : Bool) (levelCap : Nat) (fits : 2 ≤ levelCap) :
    Sections ⟨size pad, size pad, ⟨5, levelCap⟩, 0⟩ .optional
      (source tail pad) (frame pad) (slots.map Option.isSome) (raw pad) := by
  refine ⟨.ofList [3, 29], .optional, false, by cases pad <;> rfl, ?_, rfl, ⟨_, levels, rfl⟩, ?_⟩
  · simp only [FlatColumn.frameBody, Footer.fileBytes, Bytes.toList, ByteArray.data_extract,
      Array.toList_extract, List.extract_eq_take_drop]
    change sourceSlice (source tail pad) 28 (28 + size pad) = _
    simp only [sourceSlice, source, Bytes.toList_ofList]
    cases pad <;> rfl
  · have sizeFits : 2 + (raw pad).length ≤ size pad := by cases pad <;> decide
    exact ⟨by cases pad <;> decide, sizeFits, sizeFits, by decide, Nat.le_refl _, fits⟩

private theorem octets : lanes (slots.filterMap id) = raw false := by decide +kernel

public theorem original (tail : List UInt8) :
    let s := source tail false
    ChunkFrames framing s ⟨4, 46⟩ [frame false] ∧ FrameSlots (limits false) .optional s (frame false) slots ∧
    Page.readChunk framing s ⟨4, 46⟩ = .ok [frame false] ∧
    ∃ a, FlatColumn.pageParameters .optional 0 (frame false).value = some a ∧
      ByteStreamSplitPage.decode leaf .float a (limits false) (FlatColumn.frameBody s (frame false)) =
        .ok ⟨.floatBits, slots⟩ := by
  have chain := framed tail false
  have w : FrameSlots (limits false) .optional (source tail false) (frame false) slots := by
    refine ⟨?_, by decide, by decide, by decide⟩
    rw [octets]; exact sections tail false 2 (by decide)
  exact ⟨chain, w, Page.HeaderWire.readChunk_wire chain, (decode_wire (leaf := leaf) rfl rfl w).2⟩

public theorem original_column {sn : Snapshot.Checked} (b : FlatColumn.Binding sn ⟨"f", .float, .optional⟩)
    {g : Footer.RowGroup} {c : Footer.ColumnChunk} {tail : List UInt8}
    (src : sn.bytes = source tail false) (group : sn.groupAt 0 = some g)
    (atColumn : g.columns[b.columnOrdinal]? = some c) (arity : b.leaf.numChildren.getD 0 = 0)
    (rows : g.numRows = 5) (descriptor : c.metadata = metadata) (bounds : Footer.ColumnBounds sn.footer.start c) :
    FlatColumn.readColumn b columnLimits MixedBooleanFloat.floatPolicy
      (MixedBooleanFloat.decodeFloat columnLimits) 0 = .ok slots := by
  have w : FrameSlots (pageLimits columnLimits) .optional (source tail false) (frame false) slots := by
    refine ⟨?_, by decide, by decide, by decide⟩
    rw [octets]; exact sections tail false 18 (by decide)
  have chunk : Chunk columnLimits sn.bytes g c.metadata slots := by
    rw [descriptor, src]
    refine ⟨by rw [rows]; rfl, rfl, by decide, by simp [metadata], rfl, rfl, by decide, by decide,
      by rw [rows]; decide, by rw [rows]; rfl, [frame false], [slots], framed tail false, .cons w .nil, rfl⟩
  exact (column b arity group atColumn (by rw [descriptor]; rfl) (by rw [descriptor]; rfl) bounds chunk).1

public theorem padded (tail : List UInt8) :
    let s := source tail true
    Page.readChunk framing s ⟨4, 47⟩ = .ok [frame true] ∧
    ∃ a, FlatColumn.pageParameters .optional 0 (frame true).value = some a ∧
      ByteStreamSplitPage.decode leaf .float a (limits true) (FlatColumn.frameBody s (frame true)) =
        .error (.scalar .trailingBytes) := by
  refine ⟨Page.HeaderWire.readChunk_wire (framed tail true), ?_⟩
  exact wrong_extent (l := limits true) (leaf := leaf) rfl rfl (sections tail true 2 (by decide))
    (by decide) (by decide) (by decide) (by decide)

end Silmaril.Proofs.Formats.Parquet.ByteStreamSplitPage.V2Float
