module

public import Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Writer.Defs
import Silmaril.Formats.Arrow.MetadataWriter.Thms
import Silmaril.Formats.Arrow.StreamWriter.Thms
import Silmaril.Prelude.Bytes.Thms

public section

namespace Silmaril.Proofs.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Writer

open Silmaril.Formats Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.FlatProjection.Events
open Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc
open Arrow.MixedFlat.Timestamp (Batch)
open Arrow.MixedFlat.Timestamp.Writer (emitSchema emitRecord serialize)

variable {checked : Checked} {framing : Page.Limits} (p : Int32Projection checked framing)

private theorem fields_length : p.ipcStream.fields.length = checked.width := by
  simp [Int32Projection.ipcStream, fields, Int32Projection.schema]

private theorem schemaSize_eq : Arrow.MixedFlat.Timestamp.Writer.schemaSize p.ipcStream.fields = p.schemaSize := by
  simp only [Arrow.MixedFlat.Timestamp.Writer.schemaSize, Int32Projection.schemaSize,
    Arrow.MetadataWriter.Wire.schemaPayloadSize, Int32Projection.ipcStream, fields,
    Int32Projection.schema, Int32Projection.ipcFields, List.length_ofFn, List.map_ofFn,
    Nat.mul_comm 4, ← Nat.add_assoc]
  rfl

private theorem fieldBytes_eq : p.ipcStream.fields.map Arrow.MixedFlat.Timestamp.Writer.fieldBytes =
    p.ipcFields.map Arrow.MetadataWriter.Wire.fieldBytes := by
  simp only [Int32Projection.ipcStream, fields, Int32Projection.ipcFields, List.map_ofFn]
  rfl

private theorem checkFields {ε : Type} (fs : List Arrow.MixedFlat.Timestamp.Field) (start : Nat)
    (check : Arrow.MixedFlat.Timestamp.Field × Nat → Except ε Unit)
    (ok : ∀ f ∈ fs, ∀ i, check (f, i) = .ok ()) :
    (fs.zipIdx start).forM check = .ok () := by
  induction fs generalizing start with
  | nil => rfl
  | cons f fs ih =>
    rw [List.zipIdx_cons, List.forM, ok f (by simp), ih _ (fun f mem => ok f (by simp [mem]))]
    rfl

theorem emitSchema_int32 {limits : Arrow.Limits} (width : checked.width ≤ limits.fields)
    (signed : p.schemaSize < 2^31) (budget : p.schemaSize ≤ limits.metadataBytes) :
    emitSchema limits p.ipcStream.fields = .ok p.schemaFrame ∧
      p.schemaFrame.wf = true ∧ p.schemaFrame.len = 8 + p.schemaSize ∧
      Arrow.readEnvelope limits p.schemaFrame 0 = .ok (.metadata p.schemaSize) := by
  constructor
  · unfold emitSchema
    rw [checkFields]
    · simp only [fields_length, schemaSize_eq, fieldBytes_eq, Nat.not_lt.mpr width,
        Nat.not_le.mpr signed, Nat.not_lt.mpr budget, ↓reduceIte, bind, Except.bind, pure, Except.pure]
      rfl
    · intro f mem i
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp mem
      rfl
  · let message : Arrow.Message := ⟨.schema p.ipcFields, 0⟩
    have wf : (Arrow.MetadataWriter.Wire.schemaBytes p.ipcFields 0).wf = true :=
      KBytes.wf_append (by decide +kernel) (Arrow.MetadataWriter.Wire.schemaPayload_wf _)
    have size : (Arrow.MetadataWriter.Wire.schemaBytes p.ipcFields 0).len = p.schemaSize :=
      congrArg (48 + ·) (Arrow.MetadataWriter.Wire.schemaPayload_size _)
    obtain ⟨pos, aligned⟩ := Arrow.MetadataWriter.wireSize_aligned message
    exact ⟨KBytes.wf_append rfl wf, congrArg (8 + ·) size,
      Arrow.StreamWriter.readEnvelope_of_metadata pos signed aligned budget size.ge⟩

theorem serialize_int32_prefix {output : Arrow.ObservationLimits} (fits : p.PrefixFits output) :
    serialize output p.ipcStream =
      (p.ipcStream.batches.zipIdx.mapM fun (batch, index) =>
        (emitRecord output p.ipcStream.fields batch).mapError (Arrow.MixedFlat.Timestamp.Writer.Error.record index)).map
          fun (records : List KBytes) => p.schemaFrame ++ records.foldr (· ++ ·) Arrow.StreamWriter.eos := by
  have schema := (emitSchema_int32 p fits.fields fits.signed fits.metadata).1
  have batches : p.ipcStream.batches.length ≤ output.ipc.batches := by
    simpa [Int32Projection.ipcStream] using fits.batches
  have rows : (p.ipcStream.batches.map Batch.rowCount).sum = p.batch.rowCount := by
    simp only [Int32Projection.ipcStream, List.map_ofFn, Int32Projection.batch]
    rfl
  simp only [serialize, Nat.not_lt.mpr batches, Arrow.Body.checkBudget, fields_length, rows,
    Nat.not_lt.mpr fits.rows, Nat.not_lt.mpr fits.cells, ↓reduceIte, schema, Except.mapError,
    bind, Except.bind, pure, Except.pure]
  rfl

private theorem batchInput_cast {s t : Schema} (h : s = t) (b : Silmaril.Relational.Scan.Columns s Cell) :
    batchInput (h ▸ b) = batchInput b := by cases h; rfl

theorem observation_int32_batches :
    observation (⟨List.ofFn p.groupBatch, .eos⟩ : Trace checked) = p.ipcStream := by
  refine congrArg₂ Arrow.MixedFlat.Timestamp.Stream.mk (congrArg fields p.schema_eq) ?_
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  simp only [Function.comp_apply, Int32Projection.groupBatch, batchInput_cast]
  rfl

end Silmaril.Proofs.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Writer
