module

public import Silmaril.Formats.Feather.V2.Temporal.Time.Mixed.Compressed.Defs
import Silmaril.Formats.Feather.V2.Temporal.Time.Mixed.Thms
import Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed.Compressed.Thms
import Silmaril.Formats.Feather.V2.Temporal.Metadata.Lz4.Thms
import Silmaril.Formats.Arrow.Metadata.Thms
import Silmaril.Formats.Arrow.Writer.Thms
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Time.Mixed.Groups
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Time.Mixed.Record
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Date64.Mixed.Record
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Date64.Mixed.Compressed.Record

namespace Silmaril.Proofs.Formats.Feather.V2.Temporal.Time.Mixed.Compressed

open Silmaril.Formats.Arrow hiding Limits Error
open Silmaril.Formats.Feather.V2.Temporal Silmaril.Formats.Feather.V2.Temporal.Time
open Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed.Compressed (Codec Limits Expansion readCodec expand expanded)
open Silmaril.Formats.Feather.V2.Temporal.Time.Mixed.Compressed

variable {limits : Limits} {sch msg body : KBytes}

public theorem expand_iff {c : Codec} {ds : List Buffer} {parts : List KBytes} {n : Nat}
    (w : Expansion limits body ds c parts n) (ys : List KBytes) :
    expand limits c body.len body ds = .ok ys ↔
      BodyCompression.Internal.compactSource 32 body = true ∧ ys = parts := by
  constructor
  · intro h
    have compact := Date64.Mixed.Compressed.compact_of_expand h
    exact ⟨compact, Except.ok.inj (h.symm.trans (expanded w compact).1)⟩
  · rintro ⟨compact, rfl⟩
    exact (expanded w compact).1

variable (w : RecordAt limits sch msg body)

private theorem metadata :
    BodyCompression.readMetadataWith w.codec.tag limits.observation.ipc (w.fields.map descriptor) msg =
      .ok ⟨w.batch, body.len⟩ := by
  obtain ⟨_, ⟨s⟩⟩ := w.header
  exact Metadata.Lz4.read_metadata_with w.metadata (by simpa using s.budget) (by simpa using w.nodes) w.arity

public theorem codec : readCodec limits.observation.ipc msg = .ok w.codec := by
  rw [readCodec, BodyCompression.readBodyCodec_of_metadata (metadata w)]
  cases w.codec <;> rfl

private theorem packed_iff (compact : BodyCompression.Internal.compactSource 32 body = true)
    (rows : w.batch.rowCount ≤ limits.observation.totalRows)
    (cells : w.fields.length * w.batch.rowCount ≤ limits.observation.totalCells)
    (out : Mixed.Result) :
    readPacked limits.observation w.fields w.batch w.parts = .ok out ↔
      w.padded ≤ limits.observation.ipc.bodyBytes ∧ out.fields = w.fields ∧
      out.rowCount = w.batch.rowCount ∧ List.Forall₂ Mixed.Observes w.values out.columns := by
  obtain ⟨_, wf, len, _⟩ := expanded w.expansion compact
  obtain ⟨_, ⟨s⟩⟩ := w.header
  have width := s.budget
  have cap := w.metadata.budget
  have ordered := Writer.packBuffers_fits w.parts
  have align := Writer.packBuffers_aligned 0 w.parts
  let p := Writer.packBuffers 0 w.parts
  by_cases fits : w.padded ≤ limits.observation.ipc.bodyBytes
  swap
  · have short := Nat.lt_of_not_ge (len ▸ fits)
    simp [readPacked, MixedFlat.bindBatch, MixedFlat.Timestamp.recordMetadata, wf, align, short,
      fits, Except.mapError, bind, Except.bind]
  have size := len.le.trans fits
  have plan : MixedFlat.bindBatch {observation := limits.observation} (w.fields.map Mixed.Field.layout)
      (MixedFlat.Timestamp.recordMetadata {w.batch with buffers := p.1} p.2.len) p.2 =
      .ok ⟨w.assignment, wf, rfl, ordered⟩ := by
    simp [p, MixedFlat.bindBatch, MixedFlat.Timestamp.recordMetadata, wf, align,
      Nat.not_lt.mpr size, Nat.not_lt.mpr width, Nat.not_lt.mpr cap, Body.checkBudget,
      Nat.not_lt.mpr rows, Nat.not_lt.mpr cells, assigned w.assignment, ordered,
      Except.mapError, bind, Except.bind, pure, Except.pure]
  dsimp only [p] at plan
  simp only [readPacked, plan, fits, true_and, Except.mapError, bind, Except.bind, pure, Except.pure]
  rcases out with ⟨fs, n, cs⟩
  let e := Mixed.mapGroups Mixed.Field.layout w.fields w.assignment (Mixed.readColumn limits.observation.ipc p.2)
  have cols : e = .ok cs ↔ List.Forall₂ Mixed.Observes w.values cs := by
    apply Mixed.mapGroups_iff w.assignment w.columns
    intro pair mem i x h col
    obtain ⟨present, same, bounded⟩ := group_fits w.assignment ordered mem
    exact Mixed.column_iff h same bounded wf align size
      ((List.length_pos_of_mem present).trans_le width) cap i col
  change (e >>= fun ys => Except.ok (Mixed.Result.mk w.fields w.batch.rowCount ys)) = .ok ⟨fs, n, cs⟩ ↔ _
  rw [← cols]
  cases e <;> simp [bind, Except.bind, eq_comm]

public theorem read_iff (prior : Nat) (out : Mixed.Result) :
    readRecord limits sch msg body prior = .ok out ↔ Fits w prior ∧
      out.fields = w.fields ∧ out.rowCount = w.batch.rowCount ∧
      List.Forall₂ Mixed.Observes w.values out.columns := by
  simp only [Mixed.Compressed.readRecord, codec w, readWith, Mixed.read_schema w.header, metadata w,
    Nat.not_lt.mpr w.physicalLimit, ↓reduceIte, Except.mapError, bind, Except.bind, Fits]
  by_cases r : prior + w.batch.rowCount ≤ limits.observation.totalRows
  swap
  · simp [Body.checkBudget, r, Nat.lt_of_not_ge r]
  by_cases c : w.fields.length * (prior + w.batch.rowCount) ≤ limits.observation.totalCells
  swap
  · simp [Body.checkBudget, c, Nat.lt_of_not_ge c, Nat.not_lt.mpr r]
  simp only [Body.checkBudget, Nat.not_lt.mpr r, Nat.not_lt.mpr c, ↓reduceIte, r, c, and_true]
  change ((expand limits w.codec body.len body w.batch.buffers).mapError Error.compression >>= fun parts =>
    (readPacked limits.observation w.fields w.batch parts).mapError Error.mixed) = .ok out ↔ _
  rw [Date64.Mixed.bind_iff]
  simp only [Date64.Mixed.mapped, expand_iff w.expansion]
  have row := Nat.le_add_left w.batch.rowCount prior
  have pack := fun h => packed_iff w h (row.trans r) ((Nat.mul_le_mul_left _ row).trans c) out
  constructor
  · rintro ⟨_, ⟨compact, rfl⟩, read⟩
    obtain ⟨size, obs⟩ := (pack compact).mp read
    exact ⟨⟨compact, size⟩, obs⟩
  · rintro ⟨⟨compact, size⟩, obs⟩
    exact ⟨_, ⟨compact, rfl⟩, (pack compact).mpr ⟨size, obs⟩⟩

public theorem accepted_iff (prior : Nat) :
    (∃ out, readRecord limits sch msg body prior = .ok out) ↔ Fits w prior ∧ ∀ x ∈ w.values, Mixed.Valid x := by
  simp only [read_iff w, ← exists_columns]
  constructor
  · rintro ⟨out, cap, _, _, cols⟩; exact ⟨cap, out.columns, cols⟩
  · rintro ⟨cap, cs, cols⟩; exact ⟨⟨w.fields, w.batch.rowCount, cs⟩, cap, rfl, rfl, cols⟩

end Silmaril.Proofs.Formats.Feather.V2.Temporal.Time.Mixed.Compressed
