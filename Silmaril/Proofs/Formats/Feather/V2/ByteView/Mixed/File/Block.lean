module

public import Silmaril.Formats.Feather.V2.ByteView.Mixed.File.Defs
import Silmaril.Formats.Feather.V2.ByteView.Mixed.Thms
import Silmaril.Proofs.Formats.Feather.V2.ByteView.Mixed.File.Index
import Silmaril.Formats.Arrow.Framing.Thms
import Silmaril.Formats.Arrow.MixedFlat.File.Thms
import Silmaril.Prelude.Bytes.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.ByteView.Mixed.File

open Silmaril.Formats.Arrow
open Silmaril.Formats.Feather.V2.ByteView.Mixed
open Silmaril.Formats.Feather.V2.ByteView.Mixed.File

variable {limits : MixedFlat.Limits} {input s : KBytes} {fs : List MixedFlat.Field}
  {b : FileBlock} {out : MixedFlat.Observed}

private theorem body_start (size : 8 ≤ b.metadataLength) :
    (range b).bodyStart = b.offset + b.metadataLength := by
  change b.offset + 8 + (b.metadataLength - 8) = _
  omega

public theorem slices (size : 8 ≤ b.metadataLength) (w : Frame limits input fs b) :
    (MixedFlat.File.metadataSlice input b).toList =
        (input.toList.drop (b.offset + 8)).take (b.metadataLength - 8) ∧
    (range b).bodySlice input = MixedFlat.File.bodySlice input b ∧
    (MixedFlat.File.bodySlice input b).toList =
        (input.toList.drop (b.offset + b.metadataLength)).take b.bodyLength ∧
    w.record.bodyLength = b.bodyLength := by
  obtain ⟨_, md, body, length⟩ := frame_exact w
  have slab : (range b).bodySlice input = MixedFlat.File.bodySlice input b := by
    unfold MixedFlat.Stream.BatchRange.bodySlice
    rw [body_start size]
    rfl
  rw [slab, body_start size] at body
  exact ⟨md, slab, body, length⟩

public theorem block_read (size : 8 ≤ b.metadataLength) (w : Frame limits input fs b) :
    MixedFlat.File.readRecord limits input fs b =
      (MixedFlat.readParsed limits fs w.record ((range b).bodySlice input)).mapError .decode := by
  obtain ⟨env, _, _, extent⟩ := frame_exact w
  have len : 8 + (b.metadataLength - 8) = b.metadataLength := by omega
  have bd : readBody limits.observation.ipc input (range b).bodyStart b.bodyLength =
      .ok ((range b).bodySlice input) :=
    (readBody_iff ..).mpr ⟨w.aligned, w.padded, w.bound, w.inside, rfl⟩
  rw [body_start size] at bd
  change readEnvelope _ _ b.offset = .ok (.metadata (b.metadataLength - 8)) at env
  change w.record.bodyLength = b.bodyLength at extent
  have md : MixedFlat.readMetadata _ _ _ fs (MixedFlat.File.metadataSlice input b) = .ok w.record :=
    metadata_eq w.metadata
  simp [MixedFlat.File.readRecord, env, len, md, extent, bd, Except.mapError, bind, Except.bind]

private theorem fresh (w : Frame limits input fs b)
    (h : MixedFlat.readParsed limits fs w.record ((range b).bodySlice input) = .ok out) :
    Within limits.observation fs.length w.record.batch.rowCount := by
  have len : ((range b).bodySlice input).len = b.bodyLength := KBytes.len_slice ..
  have padded : ((range b).bodySlice input).len % 8 = 0 := len ▸ w.padded
  have cap : ((range b).bodySlice input).len ≤ limits.observation.ipc.bodyBytes := len ▸ w.bound
  simp only [MixedFlat.readParsed, MixedFlat.bindBatch, w.plan.source, w.plan.extent, padded,
    Nat.not_lt.mpr cap, Nat.not_lt.mpr w.metadata.fields, Nat.not_lt.mpr w.metadata.budget,
    ↓reduceDIte, ↓reduceIte, ne_eq, not_true_eq_false, Body.checkBudget] at h
  by_cases a : w.record.batch.rowCount > limits.observation.totalRows
  · simp [a, Except.mapError, bind, Except.bind] at h
  by_cases c : fs.length * w.record.batch.rowCount > limits.observation.totalCells
  · simp [a, c, Except.mapError, bind, Except.bind] at h
  exact ⟨Nat.le_of_not_gt a, Nat.le_of_not_gt c⟩

public theorem block_eq (sch : SchemaBytes limits.observation.ipc s fs)
    (h : BlockAt limits input fs b out) : MixedFlat.File.readRecord limits input fs b = .ok out := by
  obtain ⟨size, w, fit, slots⟩ := h
  rw [block_read size w, (parsed_iff w sch fit out).mpr slots]
  rfl

public theorem storage (sch : SchemaBytes limits.observation.ipc s fs)
    (size : 8 ≤ b.metadataLength) (w : Frame limits input fs b) :
    MixedFlat.File.readRecord limits input fs b = .ok out ↔
      Within limits.observation fs.length w.record.batch.rowCount ∧
      out.rowCount = w.record.batch.rowCount ∧
      ColumnsAt limits.view ((range b).bodySlice input) w.plan.assignment.groups out.columns := by
  refine ⟨?_, fun slots => block_eq sch ⟨size,w,slots⟩⟩
  rw [block_read size w]
  cases h : MixedFlat.readParsed limits fs w.record ((range b).bodySlice input) with
  | error e => simp [Except.mapError]
  | ok result =>
    intro eq
    cases Except.ok.inj eq
    have fit := fresh w h
    exact ⟨fit,(parsed_iff w sch fit _).mp h⟩

public theorem metadata_error (source : input.wf = true) (size : 8 ≤ b.metadataLength)
    (env : EnvelopeWire limits.observation.ipc input.toList b.offset (.metadata (b.metadataLength - 8)))
    {e : MixedFlat.MetadataError}
    (bad : MixedFlat.readMetadata limits.observation.ipc limits.view.dataBuffers limits.totalDataBuffers
      fs (MixedFlat.File.metadataSlice input b) = .error e) :
    MixedFlat.File.readRecord limits input fs b = .error (.metadata e) := by
  have len : 8 + (b.metadataLength - 8) = b.metadataLength := by omega
  simp [MixedFlat.File.readRecord, (readEnvelope_iff _ _ _ _ source).mpr env, len, bad,
    Except.mapError, bind, Except.bind]

public theorem block_iff (sch : SchemaBytes limits.observation.ipc s fs)
    (fr : Framed limits input fs b) :
    MixedFlat.File.readRecord limits input fs b = .ok out ↔ BlockAt limits input fs b out := by
  refine ⟨?_, block_eq sch⟩
  obtain ⟨size, ⟨w⟩⟩ := fr
  intro read
  exact ⟨size,w,(storage sch size w).mp read⟩

variable {ix : MixedFlat.File.Index input} {i : Nat}

public theorem indexed_iff (w : IndexAt limits.observation.ipc ix)
    (pos : ix.footer.blocks[i]? = some b) (fr : Framed limits input ix.footer.fields b) :
    ix.readAt limits i = .ok (some out) ↔ BlockAt limits input ix.footer.fields b out := by
  rw [← block_iff w.source.message fr, MixedFlat.File.Index.readAt, pos]
  cases h : MixedFlat.File.readRecord limits input ix.footer.fields b <;>
    simp [Option.mapM, h, Except.mapError]

public theorem indexed (w : IndexAt limits.observation.ipc ix)
    (pos : ix.footer.blocks[i]? = some b) (h : BlockAt limits input ix.footer.fields b out) :
    MixedFlat.File.readIndex limits.observation.ipc input = .ok ix ∧
    ix.readAt limits i = .ok (some out) := by
  obtain ⟨frame, _⟩ := h.2
  exact ⟨index_eq w, (indexed_iff w pos ⟨h.1,⟨frame⟩⟩).mpr h⟩

public theorem absent_iff (w : IndexAt limits.observation.ipc ix) :
    (MixedFlat.File.readIndex limits.observation.ipc input >>= fun j => j.readAt limits i) = .ok none ↔
      ix.footer.blocks[i]? = none := by
  rw [index_eq w]
  change ix.readAt limits i = .ok none ↔ _
  unfold MixedFlat.File.Index.readAt
  cases ix.footer.blocks[i]? with
  | none => simp [Option.mapM, pure, Except.pure]
  | some b =>
    cases h : MixedFlat.File.readRecord limits input ix.footer.fields b <;>
      simp [Option.mapM, h, Except.mapError]

end Silmaril.Proofs.Formats.Feather.V2.ByteView.Mixed.File
