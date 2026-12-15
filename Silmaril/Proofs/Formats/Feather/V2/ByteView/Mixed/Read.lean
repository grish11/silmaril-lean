module

public import Silmaril.Formats.Feather.V2.ByteView.Mixed.Defs
import Silmaril.Proofs.Formats.Feather.V2.ByteView.Mixed.Schema
import Silmaril.Proofs.Formats.Feather.V2.ByteView.Mixed.Metadata
import Silmaril.Proofs.Formats.Feather.V2.ByteView.Mixed.Plan
import all Silmaril.Proofs.Formats.Feather.V2.ByteView.Read
import Silmaril.Formats.Arrow.BinaryView.Column.Thms
import Silmaril.Formats.Arrow.Body.Thms
import Silmaril.Formats.Arrow.MixedFlat.Stream.Thms
import Silmaril.Formats.Arrow.Framing.Thms
import Silmaril.Prelude.Bytes.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.ByteView.Mixed

open Silmaril.Formats.Arrow
open Silmaril.Formats.Feather.V2.ByteView.Mixed

private theorem bind_ok {ε α β : Type} (x : Except ε α) (f : α → Except ε β) (z : β) :
    (x >>= f) = .ok z ↔ ∃ y, x = .ok y ∧ f y = .ok z := by
  cases x <;> simp [bind, Except.bind]

private theorem mapped {ε δ α : Type} (x : Except ε α) (f : ε → δ) (z : α) :
    x.mapError f = .ok z ↔ x = .ok z := by
  cases x <;> simp [Except.mapError]

variable {fs : List MixedFlat.Field} {s : KBytes}

public theorem schema_frame {ipc : Limits} {input : KBytes} {size : Nat}
    (source : input.wf = true) (env : EnvelopeWire ipc input.toList 0 (.metadata size))
    (sch : SchemaBytes ipc (input.slice 8 size) fs) :
    MixedFlat.Stream.readSchemaFrame ipc input = .ok (fs, 8 + size) := by
  exact (MixedFlat.Stream.readSchemaFrame_iff ..).mpr
    ⟨size, (readEnvelope_iff _ _ _ _ source).mpr env, schema_eq sch, rfl⟩

private theorem supported {ipc : Limits} (w : SchemaBytes ipc s fs) :
    ∀ f ∈ fs, f.kind ≠ .primitive .utf8 := by
  obtain ⟨_, ⟨schema⟩⟩ := w
  have fields := schema.fields
  generalize schema.first = start at fields
  generalize List.range fs.length = is at fields
  clear schema
  induction fields with
  | nil => simp
  | cons h _ ih =>
    obtain ⟨_, _, k⟩ := h
    simp only [List.forall_mem_cons]
    refine ⟨?_, ih⟩
    intro bad
    rw [bad] at k
    cases k

variable {cap : BinaryView.Column.Limits} {body : KBytes} {rows : Nat}

private theorem group_iff (g : MixedFlat.Group rows) (ok : g.field.kind ≠ .primitive .utf8)
    (c : MixedFlat.Column) :
    MixedFlat.readGroup cap body g = .ok c ↔ GroupAt cap body g c := by
  rcases g with ⟨⟨name, nullable, k⟩, node, count, bs, size, nulls, ck, width⟩
  cases k with
  | primitive t =>
    cases t with
    | utf8 => contradiction
    | int32 =>
      cases count <;> try contradiction
      change bs.length = 2 at width
      rcases bs with _ | ⟨v, _ | ⟨d, _ | more⟩⟩ <;> try {simp at width}
      cases c <;> simp [GroupAt, MixedFlat.readGroup, Body.nextColumn, Body.nextColumnUsing, bind_ok, mapped,
        pure, Except.pure, Body.readColumn_iff]
  | view k =>
    change bs.length = 2 + count.getD 0 at width
    rcases bs with _ | ⟨v, _ | ⟨d,data⟩⟩
    · simp at width; omega
    · simp at width; omega
    cases k <;> cases c <;>
      simp [GroupAt, MixedFlat.readGroup, bind_ok, mapped, pure, Except.pure, viewBuffers,
        Silmaril.Formats.Feather.V2.ByteView.ValuesAt, BinaryView.Column.readBinary_iff,
        BinaryView.Column.readUtf8_iff, texts]

private theorem groups_iff (gs : List (MixedFlat.Group rows))
    (ok : ∀ g ∈ gs, g.field.kind ≠ .primitive .utf8)
    (i : Nat) (cols : List (MixedFlat.Field × MixedFlat.Column)) :
    MixedFlat.readGroups cap body i gs = .ok cols ↔ ColumnsAt cap body gs cols := by
  unfold ColumnsAt
  induction gs generalizing i cols with
  | nil => cases cols <;> simp [MixedFlat.readGroups]
  | cons g gs ih =>
    rw [List.forall_mem_cons] at ok
    cases cols with
    | nil => simp [MixedFlat.readGroups, bind_ok, pure, Except.pure]
    | cons c cs =>
      cases c
      simp [MixedFlat.readGroups, bind_ok, mapped, pure, Except.pure, group_iff g ok.1,
        ih ok.2]
      tauto

variable {limits : MixedFlat.Limits} {input : KBytes} {r : MixedFlat.Stream.BatchRange}
  (w : FrameAt limits input fs r)

public theorem frame_exact :
    readEnvelope limits.observation.ipc input r.offset = .ok (.metadata r.metadataSize) ∧
    (r.metadataSlice input).toList = (input.toList.drop (r.offset + 8)).take r.metadataSize ∧
    (r.bodySlice input).toList = (input.toList.drop r.bodyStart).take r.bodyLength ∧
    w.record.bodyLength = r.bodyLength := by
  have inside := w.inside
  unfold MixedFlat.Stream.BatchRange.next MixedFlat.Stream.BatchRange.bodyStart at inside
  exact ⟨(readEnvelope_iff _ _ _ _ w.source).mpr w.envelope, KBytes.toList_slice _ _ _ w.source (by omega),
    KBytes.toList_slice _ _ _ w.source w.inside, w.plan.extent.trans (KBytes.len_slice ..)⟩

private theorem budget (l : ObservationLimits) (width n : Nat) :
    Body.checkBudget l width n = .ok () ↔ Within l width n := by
  simp [Body.checkBudget, Within]
  split <;> simp_all

public theorem parsed_iff (sch : SchemaBytes limits.observation.ipc s fs)
    (fit : Within limits.observation fs.length w.record.batch.rowCount) (result : MixedFlat.Observed) :
    MixedFlat.readParsed limits fs w.record (r.bodySlice input) = .ok result ↔
      result.rowCount = w.record.batch.rowCount ∧
        ColumnsAt limits.view (r.bodySlice input) w.plan.assignment.groups result.columns := by
  have len : (r.bodySlice input).len = r.bodyLength := KBytes.len_slice ..
  have bound := bind_eq w.plan (len ▸ w.padded) (len ▸ w.bound) w.metadata.fields w.metadata.budget fit
  have ok : ∀ g ∈ w.plan.assignment.groups, g.field.kind ≠ .primitive .utf8 := by
    intro g mem
    apply supported sch
    have h : g.field ∈ w.plan.assignment.groups.map MixedFlat.Group.field := List.mem_map.mpr ⟨g, mem, rfl⟩
    simpa only [w.plan.assignment.fieldsExact] using h
  cases result
  simp [MixedFlat.readParsed, bound, bind_ok, groups_iff _ ok, pure, Except.pure]
  tauto

public theorem batch_iff (sch : SchemaBytes limits.observation.ipc s fs)
    (fit : Within limits.observation fs.length w.record.batch.rowCount) (result : MixedFlat.Observed) :
    MixedFlat.readBatch limits s (r.metadataSlice input) (r.bodySlice input) = .ok result ↔
      result.rowCount = w.record.batch.rowCount ∧
        ColumnsAt limits.view (r.bodySlice input) w.plan.assignment.groups result.columns := by
  simp [MixedFlat.readBatch, schema_eq sch, metadata_eq w.metadata, Except.mapError, bind,
    Except.bind, parsed_iff w sch fit]

public theorem record_iff (sch : SchemaBytes limits.observation.ipc s fs)
    (before : Nat) (b : MixedFlat.Stream.Batch) :
    MixedFlat.Stream.readRecord limits input fs before r.offset r.metadataSize = .ok b ↔
      b.range = r ∧ Within limits.observation fs.length (before + w.record.batch.rowCount) ∧
      b.observed.rowCount = w.record.batch.rowCount ∧
      ColumnsAt limits.view (r.bodySlice input) w.plan.assignment.groups b.observed.columns := by
  have md := metadata_eq w.metadata
  unfold MixedFlat.Stream.BatchRange.metadataSlice at md
  have bd : readBody limits.observation.ipc input (r.offset + 8 + r.metadataSize) r.bodyLength =
      .ok (r.bodySlice input) :=
    (readBody_iff ..).mpr ⟨w.aligned, w.padded, w.bound, w.inside, rfl⟩
  rw [MixedFlat.Stream.readRecord_iff, MixedFlat.Stream.RecordWire]
  simp [md, (frame_exact w).2.2.2, bd, budget]
  by_cases fit : Within limits.observation fs.length (before + w.record.batch.rowCount)
  · have single : Within limits.observation fs.length w.record.batch.rowCount :=
      ⟨(Nat.le_add_left ..).trans fit.1, (Nat.mul_le_mul_left _ (Nat.le_add_left ..)).trans fit.2⟩
    rw [parsed_iff w sch single]
    tauto
  · simp [fit]

end Silmaril.Proofs.Formats.Feather.V2.ByteView.Mixed
