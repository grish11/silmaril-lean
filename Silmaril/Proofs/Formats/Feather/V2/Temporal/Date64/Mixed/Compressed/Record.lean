module

public import Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed.Compressed.Defs
import Silmaril.Formats.Feather.V2.Temporal.Metadata.Date64.Mixed.Thms
import Silmaril.Formats.Feather.V2.Temporal.Metadata.Lz4.Thms
import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Lz4.Thms
import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Zstd.Thms
import Silmaril.Formats.Feather.V2.Temporal.Inversion.Lz4.Thms
import Silmaril.Formats.Feather.V2.Temporal.Inversion.Zstd.Thms
import Silmaril.Formats.Arrow.Metadata.Thms
import Silmaril.Formats.Arrow.Writer.Thms
import Silmaril.Formats.Arrow.Writer.Packed.Thms
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Date64.Mixed.Record

namespace Silmaril.Proofs.Formats.Feather.V2.Temporal.Date64.Mixed.Compressed

open Silmaril.Formats.Arrow hiding Limits Error
open Silmaril.Formats.Feather.V2.Temporal Silmaril.Formats.Feather.V2.Temporal.Date64
open Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed.Compressed

variable {limits : Limits} {sch msg body : KBytes} {ds : List Buffer}
  {c : Codec} {parts : List KBytes} {n : Nat}

public theorem expanded (w : Expansion limits body ds c parts n)
    (compact : BodyCompression.Internal.compactSource 32 body = true) :
    expand limits c body.len body ds = .ok parts ∧
      let p := Writer.packBuffers 0 parts
      p.2.wf = true ∧ p.2.len = n ∧ Writer.PackedWire p.2.toList 0 parts p.1 := by
  cases w with
  | lz4 wire =>
    obtain ⟨_, h, _, _, eq, wf, windows⟩ := MixedDay.Lz4.expand wire compact
    rw [eq] at windows
    exact ⟨by simp [expand, h, eq, Except.mapError, bind, Except.bind, pure, Except.pure],
      wf, MixedDay.Lz4.packed_length wire compact, windows⟩
  | zstd wire =>
    obtain ⟨_, h, _, _, eq, wf, len, windows⟩ := MixedDay.Zstd.expand wire compact
    rw [eq] at windows
    exact ⟨by simp [expand, h, eq, Except.mapError, bind, Except.bind, pure, Except.pure],
      wf, len, windows⟩

private theorem compact_of_expand (h : expand limits c body.len body ds = .ok parts) :
    BodyCompression.Internal.compactSource 32 body = true := by
  cases c <;> rw [expand, bind_iff] at h <;> obtain ⟨_, e, _⟩ := h
  · exact (Inversion.Lz4.expanded ((mapped ..).mp e)).2
  · exact (Inversion.Zstd.expanded ((mapped ..).mp e)).2.2

variable (w : RecordAt limits sch msg body)

private theorem metadata :
    BodyCompression.readMetadataWith w.codec.tag limits.observation.ipc (w.fields.map descriptor) msg =
      .ok ⟨w.batch, body.len⟩ := by
  obtain ⟨_, ⟨s⟩⟩ := w.header
  exact Metadata.Lz4.read_metadata_with w.metadata
    (by simpa [← w.binding.length_eq] using s.budget) (by simpa using w.nodes) w.arity

public theorem codec : readCodec limits.observation.ipc msg = .ok w.codec := by
  have probe := BodyCompression.readBodyCodec_of_metadata (metadata w)
  rw [readCodec, probe]
  cases w.codec <;> rfl

private theorem packed_iff (wf : (Writer.packBuffers 0 w.parts).2.wf = true)
    (len : (Writer.packBuffers 0 w.parts).2.len = w.padded)
    (rows : w.batch.rowCount ≤ limits.observation.totalRows)
    (cells : w.fields.length * w.batch.rowCount ≤ limits.observation.totalCells)
    (out : Mixed.Result) :
    readPacked limits.observation w.schema w.fields w.batch w.parts = .ok out ↔
      w.padded ≤ limits.observation.ipc.bodyBytes ∧ out.schema = w.schema ∧
      out.rowCount = w.batch.rowCount ∧ List.Forall₂ Mixed.Observes w.values out.columns := by
  obtain ⟨_, ⟨s⟩⟩ := w.header
  have width := w.binding.length_eq.symm.le.trans s.budget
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
  have cols := columns_iff w.columns w.assignment.fieldsExact (w.assignment.buffersExact.symm ▸ ordered)
    wf align size width cap 0
  dsimp only [p] at plan
  simp only [readPacked, plan, fits, true_and, Except.mapError, bind, Except.bind, pure, Except.pure]
  rcases out with ⟨s, n, cs⟩
  change (Mixed.readColumns limits.observation.ipc p.2 0 w.fields w.assignment.groups >>=
    fun ys => Except.ok (Mixed.Result.mk w.schema w.batch.rowCount ys)) = .ok ⟨s, n, cs⟩ ↔ _
  rw [← cols]
  dsimp only [p]
  cases Mixed.readColumns limits.observation.ipc _ 0 w.fields w.assignment.groups <;>
    simp [bind, Except.bind, eq_comm]

public theorem read_iff (prior : Nat) (out : Mixed.Result) :
    readRecord limits sch msg body prior = .ok out ↔ Fits w prior ∧
      out.schema = w.schema ∧ out.rowCount = w.batch.rowCount ∧
      List.Forall₂ Mixed.Observes w.values out.columns := by
  obtain ⟨_, ⟨s⟩⟩ := w.header
  simp only [readRecord, codec w, readWith, Metadata.Date64.Mixed.read_schema w.header,
    s.little, bindings w.binding, metadata w, Nat.not_lt.mpr w.physicalLimit, ne_eq,
    not_true_eq_false, ↓reduceIte, Except.mapError, bind, Except.bind, Fits]
  by_cases r : prior + w.batch.rowCount ≤ limits.observation.totalRows
  swap
  · simp [Body.checkBudget, r, Nat.lt_of_not_ge r]
  by_cases c : w.fields.length * (prior + w.batch.rowCount) ≤ limits.observation.totalCells
  swap
  · simp [Body.checkBudget, c, Nat.lt_of_not_ge c, Nat.not_lt.mpr r]
  simp only [Body.checkBudget, Nat.not_lt.mpr r, Nat.not_lt.mpr c, ↓reduceIte, r, c, and_true]
  change (expand limits w.codec body.len body w.batch.buffers >>= fun parts =>
    (readPacked limits.observation w.schema w.fields w.batch parts).mapError Error.mixed) = .ok out ↔ _
  rw [bind_iff]
  simp only [mapped]
  have row := Nat.le_add_left w.batch.rowCount prior
  constructor
  · rintro ⟨parts, ok, parsed⟩
    have compact := compact_of_expand ok
    obtain ⟨decoded, wf, len, _⟩ := expanded w.expansion compact
    cases Except.ok.inj (decoded.symm.trans ok)
    obtain ⟨size, obs⟩ := (packed_iff w wf len (row.trans r) ((Nat.mul_le_mul_left _ row).trans c) out).mp parsed
    exact ⟨⟨compact, size⟩, obs⟩
  · rintro ⟨⟨compact, size⟩, obs⟩
    obtain ⟨decoded, wf, len, _⟩ := expanded w.expansion compact
    exact ⟨_, decoded, (packed_iff w wf len (row.trans r) ((Nat.mul_le_mul_left _ row).trans c) out).mpr
      ⟨size, obs⟩⟩

public theorem accepted_iff (prior : Nat) :
    (∃ out, readRecord limits sch msg body prior = .ok out) ↔ Fits w prior ∧ Mixed.Aligned w.values := by
  simp only [read_iff w, ← exists_columns]
  constructor
  · rintro ⟨out, cap, _, _, cols⟩; exact ⟨cap, out.columns, cols⟩
  · rintro ⟨cap, cs, cols⟩; exact ⟨⟨w.schema, w.batch.rowCount, cs⟩, cap, rfl, rfl, cols⟩

end Silmaril.Proofs.Formats.Feather.V2.Temporal.Date64.Mixed.Compressed
