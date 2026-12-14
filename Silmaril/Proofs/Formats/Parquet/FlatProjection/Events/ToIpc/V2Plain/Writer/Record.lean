module

public import Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Writer.Record.Defs
import Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Writer.Thms
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable.Thms
import Silmaril.Formats.Arrow.Writer.Thms
import Silmaril.Formats.Arrow.MetadataWriter.Thms
import Silmaril.Formats.Arrow.StreamWriter.Thms
import Silmaril.Prelude.Bytes.Thms
import Mathlib.Data.List.FinRange
import all Silmaril.Formats.Parquet.FlatColumn.Defs

public section

namespace Silmaril.Proofs.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Writer.Record

open Silmaril.Formats Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.FlatProjection.Events
open Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc
open Arrow.Writer (ColumnValues padding packBuffers)
open Int32Projection (recordBodySize)
open Arrow.MixedFlat.Timestamp.Writer (checkRecord compile emitRecord serialize)

variable {checked : Checked} {framing : Page.Limits} (p : Int32Projection checked framing)
  (j : Fin checked.snapshot.metadata.rowGroups.length) {output : Arrow.ObservationLimits}

private theorem zip_ofFn {α β : Type} {n : Nat} (f : Fin n → α) (g : Fin n → β) :
    (List.ofFn f).zip (List.ofFn g) = List.ofFn (fun i => (f i, g i)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.ofFn_succ, ih]

private theorem sequence_exact {α β ε : Type} {n : Nat} (xs : Fin n → α) (ys : Fin n → β)
    (step : α × Nat → Except ε β) (start : Nat) (ok : ∀ i k, step (xs i, k) = .ok (ys i)) :
    ((List.ofFn xs).zipIdx start).mapM step = .ok (List.ofFn ys) := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ, List.zipIdx_cons, List.mapM_cons, ok,
      ih _ (fun i => ys i.succ) _ (fun i => ok i.succ), List.ofFn_succ]
    rfl

theorem compile_int32_record :
    ((p.ipcStream.fields.zip (p.ipcBatch j).columns).zipIdx.mapM fun ((field, column), position) =>
      compile output (p.ipcBatch j).rowCount field column position) = .ok (p.recordColumns j) := by
  unfold Int32Projection.ipcStream fields Int32Projection.ipcBatch Int32Projection.recordColumns
  dsimp only [Int32Projection.schema]
  rw [zip_ofFn]
  apply sequence_exact
  intro i k
  have len := p.length_slots i j
  have nullable : (!((p.layout i).repetition == .optional) && (p.slots i j).any Option.isNone) = false := by
    cases h : p.layout i with
    | optional => rfl
    | required =>
      obtain ⟨_, _, _, col⟩ := p.witness i j
      obtain ⟨vs, eq⟩ := col.facts.2.2.2 h
      simp [eq]
  simp [compile, field, Arrow.MixedFlat.OrderedWriter.Column.compile, Arrow.MixedFlat.OrderedWriter.Column.length,
    ColumnValues.length, ColumnValues.nullCount, Int32Projection.ipcBatch, len, nullable,
    Except.map, Except.mapError, pure, Except.pure]

private theorem pair_sizes {α : Type} (xs : List α) (a b : Nat) :
    let sizes := xs.flatMap fun _ => [a, b]
    sizes.length = 2 * xs.length ∧
      (sizes.map fun n => n + padding n).sum = xs.length * (a + padding a + (b + padding b)) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons, List.length_cons,
      List.sum_cons, Nat.succ_mul, ih.1, ih.2]
    omega

private theorem sizes :
    let sizes := (p.ipcBatch j).columns.flatMap Arrow.MixedFlat.Timestamp.Writer.bufferSizes
    sizes.length = 2 * checked.width ∧
      (sizes.map fun n => n + padding n).sum = recordBodySize checked.width (p.ipcBatch j).rowCount := by
  simp only [Int32Projection.ipcBatch, List.ofFn_eq_map, List.flatMap_map, Arrow.MixedFlat.Timestamp.Writer.bufferSizes,
    ColumnValues.bufferSizes, p.length_slots, recordBodySize]
  simpa only [List.length_finRange] using pair_sizes (List.finRange checked.width)
    ((checked.snapshot.metadata.rowGroups[j.val].numRows.toNat + 7) / 8)
    (4 * checked.snapshot.metadata.rowGroups[j.val].numRows.toNat)

private theorem member_le_sum {x : Nat} {xs : List Nat} (mem : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => simp at mem
  | cons y ys ih =>
    rcases List.mem_cons.mp mem with rfl | h
    · simp
    · exact (ih h).trans (Nat.le_add_left _ _)

theorem checkRecord_int32 (caps : p.PrefixFits output) (fits : p.RecordFits j output) :
    checkRecord output p.ipcStream.fields (p.ipcBatch j) = .ok () := by
  have width : p.ipcStream.fields.length = checked.width := by
    simp [Int32Projection.ipcStream, fields, Int32Projection.schema]
  have count : (p.ipcBatch j).columns.length = checked.width := List.length_ofFn
  have total : (p.ipcBatch j).rowCount ≤ p.batch.rowCount := member_le_sum (List.mem_ofFn.mpr ⟨j, rfl⟩)
  obtain ⟨buffers, body⟩ := sizes p j
  have metaSize : 104 + 16 * checked.width + 16 * (2 * checked.width) = 104 + 48 * checked.width := by omega
  simp only [checkRecord, Arrow.Body.checkBudget, width, count, buffers, body, metaSize,
    Nat.not_lt.mpr caps.fields, Nat.not_lt.mpr fits.rows, Nat.not_le.mpr fits.signedRows,
    Nat.not_lt.mpr (total.trans caps.rows), Nat.not_lt.mpr ((Nat.mul_le_mul_left _ total).trans caps.cells),
    Nat.not_lt.mpr fits.metadata, Nat.not_le.mpr fits.signedMetadata, Nat.not_lt.mpr fits.body,
    Nat.not_le.mpr fits.signedBody, ne_eq, not_true_eq_false, ↓reduceIte, Except.mapError,
    bind, Except.bind, pure, Except.pure]

private theorem parts_sizes :
    ((p.recordColumns j).flatMap Prod.snd).map KBytes.len =
      (p.ipcBatch j).columns.flatMap Arrow.MixedFlat.Timestamp.Writer.bufferSizes := by
  simp only [Int32Projection.recordColumns, Int32Projection.ipcBatch, List.ofFn_eq_map,
    List.map_flatMap, List.flatMap_map, ColumnValues.emit, ColumnValues.encode, Arrow.Writer.bufferParts,
    Arrow.MixedFlat.Timestamp.Writer.bufferSizes, ColumnValues.bufferSizes, List.map_cons, List.map_nil,
    Arrow.Writer.emitBitmap_length, Arrow.Writer.emitWords_length, List.length_map]

private theorem parts_wf : ∀ piece ∈ (p.recordColumns j).flatMap Prod.snd, piece.wf = true := by
  intro piece mem
  obtain ⟨col, colmem, mem⟩ := List.mem_flatMap.mp mem
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp colmem
  simp only [ColumnValues.emit, ColumnValues.encode, Arrow.Writer.bufferParts,
    List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl <;> exact Arrow.Writer.emitWords_wf _ _

theorem packed_int32_record :
    (p.recordBuffers j).1.length = 2 * checked.width ∧
    (p.recordBuffers j).2.len = Int32Projection.recordBodySize checked.width (p.ipcBatch j).rowCount ∧
    (p.recordBuffers j).2.wf = true ∧ (p.recordBuffers j).2.len % 8 = 0 ∧
    Arrow.Writer.PackedWire (p.recordBuffers j).2.toList 0 ((p.recordColumns j).flatMap Prod.snd)
      (p.recordBuffers j).1 := by
  obtain ⟨count, extent⟩ := sizes p j
  rw [← parts_sizes] at count extent
  rw [List.length_map] at count
  rw [List.map_map] at extent
  exact ⟨(Arrow.Writer.packBuffers_count _ _).trans count, (Arrow.Writer.packBuffers_length _ _).trans extent,
    Arrow.Writer.packBuffers_wf _ _ (parts_wf p j), Arrow.Writer.packBuffers_aligned _ _,
    Arrow.Writer.packBuffers_exact _ (parts_wf p j)⟩

private theorem buffer_bound (pieces : List KBytes) (offset : Nat) (b : Arrow.Buffer)
    (mem : b ∈ (packBuffers offset pieces).1) :
    b.offset + b.length ≤ offset + (packBuffers offset pieces).2.len := by
  induction pieces generalizing offset with
  | nil => simp [packBuffers] at mem
  | cons head tail ih =>
    change b ∈ ⟨offset, head.len⟩ :: (packBuffers (offset + head.len + padding head.len) tail).1 at mem
    change _ ≤ offset + (head.len + (padding head.len + (packBuffers _ tail).2.len))
    rcases List.mem_cons.mp mem with rfl | mem
    · dsimp only
      omega
    · have := ih _ mem
      omega

private theorem nodes_count : ((p.recordColumns j).map Prod.fst).length = checked.width := by
  simp [Int32Projection.recordColumns]

private theorem metadata_size : Arrow.MetadataWriter.wireSize (p.recordMessage j) = 104 + 48 * checked.width := by
  simp only [Arrow.MetadataWriter.wireSize, Int32Projection.recordMessage, Arrow.MetadataWriter.Wire.batchSize,
    nodes_count, (packed_int32_record p j).1]
  omega

theorem record_int32_admitted (caps : p.PrefixFits output) (fits : p.RecordFits j output) :
    Arrow.StreamWriter.checkBody output.ipc (p.recordMessage j) (p.recordBuffers j).2 = .ok () ∧
      Arrow.MetadataWriter.serialize output.ipc (p.recordMessage j) =
        .ok (Arrow.MetadataWriter.encode (p.recordMessage j)) := by
  obtain ⟨count, extent, wf, aligned, _⟩ := packed_int32_record p j
  have body := extent.trans_le fits.body
  have signed := extent.trans_lt fits.signedBody
  constructor
  · simp [Arrow.StreamWriter.checkBody, Int32Projection.recordMessage, wf, aligned, Nat.not_lt.mpr body]
  · have nodes : ((p.recordColumns j).map Prod.fst).any
        (fun node => node.length ≥ 2^63 || node.nullCount ≥ 2^63) = false := by
      apply List.any_eq_false.mpr
      intro node mem
      obtain ⟨col, colmem, rfl⟩ := List.mem_map.mp mem
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp colmem
      have nulls : (p.slots i j).countP Option.isNone < 2^63 :=
        (List.countP_le_length.trans_eq (p.length_slots i j)).trans_lt fits.signedRows
      simp only [Nat.not_le.mpr nulls, Nat.not_le.mpr fits.signedRows, decide_false, Bool.or_false, Bool.false_eq_true,
        not_false_eq_true]
    have buffers : (p.recordBuffers j).1.any
        (fun b => b.offset ≥ 2^63 || b.length ≥ 2^63) = false := by
      apply List.any_eq_false.mpr
      intro b mem
      have bound : b.offset + b.length ≤ 0 + (p.recordBuffers j).2.len := buffer_bound _ 0 b mem
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      omega
    have maxBuffers : 2 * checked.width ≤ 3 * output.ipc.fields := by have := caps.fields; omega
    have domain : Arrow.MetadataWriter.checkDomain output.ipc (p.recordMessage j) = .ok () := by
      simp only [Arrow.MetadataWriter.checkDomain, Int32Projection.recordMessage, Nat.not_le.mpr signed,
        Nat.not_le.mpr fits.signedRows, Nat.not_lt.mpr fits.rows, nodes_count, count, Nat.not_lt.mpr caps.fields,
        Nat.not_lt.mpr maxBuffers, nodes, buffers, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
        pure, Except.pure]
    simp only [Arrow.MetadataWriter.serialize, domain, metadata_size, Nat.not_lt.mpr fits.metadata,
      Nat.not_le.mpr fits.signedMetadata, ↓reduceIte]

theorem frame_int32_record (caps : p.PrefixFits output) (fits : p.RecordFits j output) :
    (p.recordFrame j).wf = true ∧
      (p.recordFrame j).len = 8 + (104 + 48 * checked.width) +
        Int32Projection.recordBodySize checked.width (p.ipcBatch j).rowCount ∧
      Arrow.readEnvelope output.ipc (p.recordFrame j) 0 = .ok (.metadata (104 + 48 * checked.width)) := by
  obtain ⟨wf, size, signed, budget⟩ :=
    Arrow.MetadataWriter.serialize_extent (record_int32_admitted p j caps fits).2
  obtain ⟨positive, aligned⟩ := Arrow.MetadataWriter.wireSize_aligned (p.recordMessage j)
  rw [← size] at positive aligned
  rw [metadata_size] at size
  obtain ⟨_, body, bodyWf, _, _⟩ := packed_int32_record p j
  refine ⟨KBytes.wf_append rfl (KBytes.wf_append wf bodyWf), ?_, ?_⟩
  · change 8 + ((Arrow.MetadataWriter.encode (p.recordMessage j)).len + (p.recordBuffers j).2.len) = _
    simp only [size, body, Nat.add_assoc]
  · rw [← size]
    exact Arrow.StreamWriter.readEnvelope_of_metadata positive signed aligned budget (Nat.le_add_right _ _)

theorem emitRecord_int32_iff (caps : p.PrefixFits output) (fits : p.RecordFits j output) (bytes : KBytes) :
    emitRecord output p.ipcStream.fields (p.ipcBatch j) = .ok bytes ↔
      (let metadata := Arrow.MetadataWriter.encode (p.recordMessage j)
       Arrow.readMessage output.ipc (metadata.slice 0 metadata.len) = .ok (p.recordMessage j)) ∧
      bytes = p.recordFrame j := by
  rw [emitRecord, checkRecord_int32 p j caps fits, compile_int32_record]
  change (Arrow.StreamWriter.emitFrame output.ipc (p.recordMessage j) (p.recordBuffers j).2).mapError
    Arrow.MixedFlat.Timestamp.Writer.RecordError.ipc = .ok bytes ↔ _
  obtain ⟨body, serialized⟩ := record_int32_admitted p j caps fits
  rw [Arrow.StreamWriter.emitFrame, body, Arrow.MetadataWriter.emit, serialized]
  let metadata := Arrow.MetadataWriter.encode (p.recordMessage j)
  cases read : Arrow.readMessage output.ipc (metadata.slice 0 metadata.len) with
  | error cause => simp [metadata, read, bind, Except.bind, Except.mapError]
  | ok msg =>
    by_cases same : msg = p.recordMessage j <;>
      simp [metadata, read, same, bind, Except.bind, pure, Except.pure, Except.mapError,
        Int32Projection.recordFrame, eq_comm]

private theorem sequence_member {α β ε : Type} {xs : List α} {ys : List β} {x : α}
    {step : α × Nat → Except ε β} {start : Nat}
    (ok : (xs.zipIdx start).mapM step = .ok ys) (mem : x ∈ xs) : ∃ k y, step (x, k) = .ok y := by
  induction xs generalizing start ys with
  | nil => simp at mem
  | cons first rest ih =>
    rw [List.zipIdx_cons, List.mapM_cons] at ok
    cases h : step (first, start) with
    | error _ => simp [h, bind, Except.bind] at ok
    | ok y =>
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨_, _, h⟩
      · cases t : (rest.zipIdx (start + 1)).mapM step with
        | error _ => simp [h, t, bind, Except.bind] at ok
        | ok _ => exact ih t mem

theorem serialize_int32_records_iff (caps : p.PrefixFits output) (fits : ∀ j, p.RecordFits j output)
    (bytes : KBytes) :
    serialize output p.ipcStream = .ok bytes ↔
      (∀ j, let metadata := Arrow.MetadataWriter.encode (p.recordMessage j)
            Arrow.readMessage output.ipc (metadata.slice 0 metadata.len) = .ok (p.recordMessage j)) ∧
      bytes = p.schemaFrame ++ (List.ofFn p.recordFrame).foldr (· ++ ·) Arrow.StreamWriter.eos := by
  rw [serialize_int32_prefix p caps]
  let step := fun (entry : Arrow.MixedFlat.Timestamp.Batch × Nat) =>
    (emitRecord output p.ipcStream.fields entry.1).mapError (Arrow.MixedFlat.Timestamp.Writer.Error.record entry.2)
  let records := ((List.ofFn p.ipcBatch).zipIdx).mapM step
  let assemble := fun (frames : List KBytes) => p.schemaFrame ++ frames.foldr (· ++ ·) Arrow.StreamWriter.eos
  change records.map assemble = .ok bytes ↔ _
  have write (reads : ∀ j, let m := Arrow.MetadataWriter.encode (p.recordMessage j)
              Arrow.readMessage output.ipc (m.slice 0 m.len) = .ok (p.recordMessage j)) :
      records = .ok (List.ofFn p.recordFrame) := by
    apply sequence_exact
    intro j k
    have ok := (emitRecord_int32_iff p j caps (fits j) _).mpr ⟨reads j, rfl⟩
    simp only [step, ok, Except.mapError]
  constructor
  · intro ok
    cases result : records with
    | error _ => simp [result, Except.map] at ok
    | ok frames =>
      have reads (j : Fin checked.snapshot.metadata.rowGroups.length) :
          let m := Arrow.MetadataWriter.encode (p.recordMessage j)
          Arrow.readMessage output.ipc (m.slice 0 m.len) = .ok (p.recordMessage j) := by
        obtain ⟨k, frame, h⟩ := sequence_member result (List.mem_ofFn.mpr ⟨j, rfl⟩)
        cases emitted : emitRecord output p.ipcStream.fields (p.ipcBatch j) with
        | error _ => simp [step, emitted, Except.mapError] at h
        | ok _ => exact ((emitRecord_int32_iff p j caps (fits j) _).mp emitted).1
      rw [write reads] at ok
      exact ⟨reads, (Except.ok.inj ok).symm⟩
  · rintro ⟨reads, rfl⟩
    rw [write reads]
    rfl

end Silmaril.Proofs.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Writer.Record
