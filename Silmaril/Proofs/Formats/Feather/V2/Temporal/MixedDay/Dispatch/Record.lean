module

public import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Dispatch.Defs
import Silmaril.Formats.Arrow.Metadata.Thms
import Silmaril.Formats.Arrow.MixedFlat.Timestamp.Thms
import Silmaril.Formats.Feather.V2.Temporal.Thms
import Silmaril.Formats.Feather.V2.Temporal.Reader.Thms
import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Reader.Thms
import Silmaril.Formats.Feather.V2.Temporal.Inversion.Thms
import Silmaril.Formats.Feather.V2.Temporal.Inversion.Lz4.Thms
import Silmaril.Formats.Feather.V2.Temporal.Inversion.Zstd.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.Temporal.MixedDay.Dispatch

open Silmaril.Formats.Arrow Silmaril.Formats.Feather.V2.Temporal
open Silmaril.Formats.Feather.V2.Temporal.MixedDay.Dispatch

public theorem step {α β ε : Type} {x : Except ε α} {k : α → Except ε β} {y : β}
    (h : (x >>= k) = .ok y) : ∃ a, x = .ok a ∧ k a = .ok y := by
  cases x with
  | error => contradiction
  | ok a => exact ⟨a, rfl, h⟩

public theorem mapped {α ε δ : Type} {x : Except ε α} {wrap : ε → δ} {a : α} :
    x.mapError wrap = .ok a ↔ x = .ok a := by
  cases x <;> simp [Except.mapError]

variable {limits : MixedDay.Dispatch.Limits} {schema : SchemaReader.Schema} {prior : Nat}
  {msg body : KBytes} {t : MixedFlat.Timestamp.Batch} {c : Codec}

private theorem plain {obs : ObservationLimits} :
    readPlain obs schema prior msg body = .ok t ↔ Nonempty (PlainAt obs schema prior msg body t) := by
  constructor
  · intro h
    unfold readPlain at h
    dsimp only at h
    split at h <;> try contradiction
    rename_i little
    split at h <;> try contradiction
    rename_i width
    obtain ⟨fs, bound, h⟩ := step h
    obtain ⟨⟨hdr, len⟩, parsed, h⟩ := step h
    cases hdr with
    | schema => contradiction
    | recordBatch r =>
      obtain ⟨_, paid, h⟩ := step h
      have paid := mapped.mp paid
      unfold Body.checkBudget at paid
      split at paid <;> try contradiction
      rename_i rows
      split at paid <;> try contradiction
      rename_i cells
      obtain ⟨p, layout, height, cols⟩ := MixedFlat.Timestamp.readParsed_wire (mapped.mp h)
      have extent : len = body.len := p.extent
      subst len
      obtain ⟨header⟩ := Inversion.record_iff.mp (mapped.mp parsed)
      simp only [MixedFlat.bindBatch, p.source, p.extent, ↓reduceDIte] at layout
      split at layout <;> try contradiction
      rename_i align
      split at layout <;> try contradiction
      rename_i size
      exact ⟨⟨fs, not_not.mp little, Nat.le_of_not_gt width, MixedDay.Reader.bindings.mp (mapped.mp bound),
        r, header, p.source, not_not.mp align, Nat.le_of_not_gt size, p.ordered,
        Nat.le_of_not_gt rows, Nat.le_of_not_gt cells, p.assignment, height, Reader.readColumns_sound cols⟩⟩
  · rintro ⟨w⟩
    have fields := (MixedDay.Reader.bindings (i := 0)).mpr w.binding
    have header := Inversion.record_iff.mpr ⟨w.metadata⟩
    have le := Nat.le_add_left w.record.rowCount prior
    have slots := read_parsed (limits := obs) w.assignment w.columns w.source w.aligned w.physicalLimit
      w.ordered (w.binding.length_eq ▸ w.width) w.metadata.budget (le.trans w.rowLimit)
      ((Nat.mul_le_mul_left _ le).trans w.cellLimit)
    simp [readPlain, w.little, Nat.not_lt.mpr w.width, fields, header, Body.checkBudget,
      Nat.not_lt.mpr w.rowLimit, Nat.not_lt.mpr w.cellLimit, slots, Except.mapError, bind, Except.bind]
    exact congrArg (fun n => MixedFlat.Timestamp.Batch.mk n t.columns) w.rows.symm

public theorem codec (w : RecordAt limits schema prior msg body t c) :
    readCodec limits.observation.ipc msg = .ok c := by
  cases c <;> obtain ⟨r⟩ := w
  · have h := BodyCompression.readBodyCodec_of_plain (Inversion.record_iff.mpr ⟨r.metadata⟩)
    simp [readCodec, h, Except.mapError, bind, Except.bind, pure, Except.pure]
  · have width := r.binding.length_eq ▸ r.width
    have h := (Inversion.Lz4.metadata_iff (fields := r.fields.map MixedDay.Lz4.descriptorField)).mpr
      ⟨⟨r.metadata⟩, by simpa using width, by simpa using r.nodes, r.arity⟩
    rw [← BodyCompression.readMetadataWith_lz4] at h
    simp [readCodec, BodyCompression.readBodyCodec_of_metadata h, Except.mapError, bind, Except.bind,
      pure, Except.pure]
  · have width := r.binding.length_eq ▸ r.width
    have h := (Inversion.Zstd.metadata_iff (fields := r.fields.map MixedDay.Lz4.descriptorField)).mpr
      ⟨⟨r.metadata⟩, by simpa using width, by simpa using r.nodes, r.arity⟩
    rw [← BodyCompression.readMetadataWith_zstd] at h
    simp [readCodec, MixedDay.Dispatch.Limits.observation, BodyCompression.readBodyCodec_of_metadata h,
      Except.mapError, bind, Except.bind, pure, Except.pure]

private theorem selected :
    readWith limits schema prior msg body c = .ok t ↔ RecordAt limits schema prior msg body t c ∧ c.Fits body := by
  cases c with
  | plain => simpa [readWith, RecordAt, Codec.Fits] using (plain (obs := limits.observation))
  | lz4 => exact mapped.trans Inversion.Lz4.record_iff
  | zstd => exact mapped.trans Inversion.Zstd.record_iff

public theorem record_iff :
    readRecord limits schema prior msg body = .ok t ↔
      ∃ c, RecordAt limits schema prior msg body t c ∧ c.Fits body := by
  constructor
  · intro h
    obtain ⟨c, _, h⟩ := step h
    exact ⟨c, selected.mp h⟩
  · rintro ⟨c, w, fits⟩
    rw [readRecord, codec w]
    exact selected.mpr ⟨w, fits⟩

end Silmaril.Proofs.Formats.Feather.V2.Temporal.MixedDay.Dispatch
