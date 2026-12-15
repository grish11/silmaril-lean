module

public import Silmaril.Formats.Feather.V2.Decimal128.Mixed.Dispatch.Defs
import Silmaril.Formats.Feather.V2.Decimal128.Mixed.File.Thms
import Silmaril.Formats.Feather.V2.Decimal128.Mixed.Compressed.Thms
import Silmaril.Formats.Feather.V2.Temporal.Metadata.Thms
import Silmaril.Formats.Arrow.Metadata.Thms
import Silmaril.Formats.Arrow.FileReader.Thms
import Silmaril.Formats.Arrow.Framing.Thms
import Silmaril.Prelude.Bytes.Thms
import all Silmaril.Proofs.Formats.Feather.V2.Decimal128.Mixed.File.Read
import all Silmaril.Proofs.Formats.Feather.V2.Decimal128.Mixed.Precision
import all Silmaril.Formats.Feather.V2.Decimal128.Mixed.Dispatch.Reader.Defs

namespace Silmaril.Proofs.Formats.Feather.V2.Decimal128.Mixed.Dispatch

open Temporal
open Silmaril.Formats.Arrow hiding Limits Error
open Silmaril.Formats.Feather.V2.Temporal Silmaril.Formats.Feather.V2.Decimal128
open Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed.Dispatch (Limits probe compressedTag)
open Silmaril.Formats.Feather.V2.Decimal128.Mixed.Dispatch

private theorem bind_iff {α β ε : Type} (e : Except ε α) (k : α → Except ε β) (b : β) :
    (e >>= k) = .ok b ↔ ∃ a, e = .ok a ∧ k a = .ok b := by
  cases e <;> simp [bind, Except.bind]

private theorem mapped {α ε δ : Type} (e : Except ε α) (wrap : ε → δ) (a : α) :
    e.mapError wrap = .ok a ↔ e = .ok a := by
  cases e <;> simp [Except.mapError]

variable {limits : Limits} {input : KBytes} {ix : Mixed.File.Index} {e : Entry} {b : FileBlock}
  (w : Mixed.File.IndexAt limits.observation.ipc input ix)

include w in
private theorem prefix_eq (mem : b ∈ ix.blocks)
    (env : EnvelopeWire limits.observation.ipc input.toList b.offset (.metadata (b.metadataLength - 8))) :
    probe limits.observation.ipc input b =
      MixedDay.Dispatch.readCodec limits.observation.ipc (DateFile.metadataSlice input b) := by
  have size := (w.fits.block_range mem).2.2.1
  have h := (readEnvelope_iff _ _ _ _ w.span.source).mpr env
  have eq : 8 + (b.metadataLength - 8) = b.metadataLength := by omega
  simp [probe, h, eq, Except.mapError, bind, Except.bind]

private theorem compressed_probe (mem : b ∈ ix.blocks)
    (env : EnvelopeWire limits.observation.ipc input.toList b.offset (.metadata (b.metadataLength - 8)))
    {len : Nat} (r : Mixed.Compressed.StoredAt limits (input.slice 16 w.schemaSize)
      (DateFile.metadataSlice input b) len) :
    probe limits.observation.ipc input b = .ok (compressedTag r.codec) := by
  rw [prefix_eq w mem env]
  have h := Mixed.Compressed.codec r
  unfold Date64.Mixed.Compressed.readCodec at h
  rw [bind_iff] at h
  obtain ⟨tag, raw, h⟩ := h
  rw [mapped] at raw
  simp only [MixedDay.Dispatch.readCodec, raw, Except.mapError, bind, Except.bind]
  split at h <;> try contradiction
  all_goals rw [← Except.ok.inj h]; rfl

public theorem codec (mem : e.block ∈ ix.blocks) (r : BlockAt limits w e) :
    probe limits.observation.ipc input e.block = .ok e.codec := by
  cases r with
  | plain r =>
    have h := BodyCompression.readBodyCodec_of_plain (Metadata.read_record r.record.metadata)
    rw [prefix_eq w mem r.envelope]
    simp [MixedDay.Dispatch.readCodec, h, Except.mapError, bind, Except.bind, pure, Except.pure]
  | compressed env r => exact compressed_probe w mem env r.toStoredAt

public theorem compressed_eq (mem : b ∈ ix.blocks) (cap : b.bodyLength ≤ limits.observation.ipc.bodyBytes)
    (prior : Nat) (c : Date64.Mixed.Compressed.Codec) :
    readCompressed limits input ix prior b c =
      Mixed.Compressed.readWith limits (input.slice 16 w.schemaSize) (DateFile.metadataSlice input b)
        (DateFile.bodySlice input b) prior c := by
  obtain ⟨_, align, _, pad, bodyAlign, inside⟩ := w.fits.block_range mem
  have extent := w.span.extent
  have raw := (readBody_iff limits.observation.ipc input (b.offset + b.metadataLength)
    b.bodyLength (DateFile.bodySlice input b)).mpr
    ⟨by omega, bodyAlign, cap, inside.trans (by omega), rfl⟩
  simp only [readCompressed, raw, Mixed.Compressed.readWith, Mixed.read_schema w.message,
    Except.mapError, bind, Except.bind]

private theorem with_compressed (c : Date64.Mixed.Compressed.Codec) (prior : Nat) :
    readWith limits input ix prior b (compressedTag c) =
      (readCompressed limits input ix prior b c).mapError .compressed := by
  cases c <;> rfl

private theorem compressed_fits (c : Date64.Mixed.Compressed.Codec) (body : KBytes) :
    (compressedTag c).Fits body ↔ BodyCompression.Internal.compactSource 32 body = true := by
  cases c <;> rfl

public theorem block_iff (mem : e.block ∈ ix.blocks) (r : BlockAt limits w e) (prior : Nat) (y : Mixed.Result) :
    readBlock limits input ix prior e.block = .ok y ↔
      Mixed.File.Budget limits.observation ix (prior + e.batch.rows) ∧
      LocalFits limits input e ∧ Mixed.File.Observed .physical ix e.batch y := by
  rw [readBlock, codec w mem r]
  change readWith limits input ix prior e.block e.codec = .ok y ↔ _
  cases r with
  | plain r =>
    have cap := r.record.size
    rw [DateFile.bodySlice, KBytes.len_slice] at cap
    simp only [readWith, mapped, LocalFits, MixedDay.Dispatch.Codec.Fits, cap, true_and]
    have schema := Except.ok.inj ((Mixed.read_schema r.record.header).symm.trans (Mixed.read_schema w.message))
    rw [Mixed.File.block_eq w mem r.envelope cap, Mixed.read_iff r.record, schema, r.rows, r.slots]
    simp only [Mixed.File.Budget, Mixed.File.Observed, Mixed.File.Batch.fits, and_true, and_assoc]
  | compressed env r =>
    have cap := r.physicalLimit
    rw [DateFile.bodySlice, KBytes.len_slice] at cap
    have schema := Except.ok.inj ((Mixed.read_schema r.header).symm.trans
      (Mixed.read_schema w.message))
    simp only [with_compressed, mapped, LocalFits, compressed_fits]
    rw [compressed_eq w mem cap, ← Mixed.Compressed.selected (Mixed.Compressed.codec r.toStoredAt),
      Mixed.Compressed.read_iff r, Mixed.Compressed.Within, schema]
    simp only [Mixed.File.Budget, Mixed.File.Observed, Mixed.File.Batch.fits, and_true]
    tauto

private theorem visit_iff {mode : Mixed.File.Mode} (mem : e.block ∈ ix.blocks)
    (r : BlockAt limits w e) (prior : Nat) (y : Mixed.Result) :
    visit mode limits input ix prior e.block = .ok y ↔
      Mixed.File.Budget limits.observation ix (prior + e.batch.rows) ∧
      LocalFits limits input e ∧ Mixed.File.Observed mode ix e.batch y := by
  have physical := block_iff w mem r prior y
  cases mode with
  | physical =>
    rw [← physical, visit]
    cases readBlock limits input ix prior e.block <;> simp [bind, Except.bind, pure, Except.pure]
  | checked =>
    simp only [Mixed.File.Observed, Mixed.File.Batch.fits, and_true, ← and_assoc] at physical ⊢
    rw [← physical]
    unfold visit
    cases h : readBlock limits input ix prior e.block with
    | error e => simp [bind, Except.bind]
    | ok z =>
      have obs := ((block_iff w mem r prior z).mp h).2.2.2.2.1
      rw [← check_iff obs 0]
      cases hc : Mixed.check 0 z.columns <;>
        simp [hc, Except.mapError, bind, Except.bind, pure, Except.pure]

private theorem compressed_fresh {prior : Nat} {c : Date64.Mixed.Compressed.Codec} {y : Mixed.Result}
    (h : readCompressed limits input ix prior b c = .ok y) :
    readCompressed limits input ix 0 b c = .ok y := by
  unfold readCompressed at h ⊢
  dsimp only at h ⊢
  rw [bind_iff] at h ⊢
  obtain ⟨body, raw, h⟩ := h
  refine ⟨body, raw, ?_⟩
  rw [bind_iff] at h ⊢
  obtain ⟨m, messageRead, h⟩ := h
  refine ⟨m, messageRead, ?_⟩
  by_cases bad : m.bodyLength > limits.observation.ipc.bodyBytes
  · rw [ite_eq_left bad] at h; contradiction
  rw [ite_eq_right bad, bind_iff] at h ⊢
  obtain ⟨⟨⟩, cap, rest⟩ := h
  refine ⟨(), ?_, rest⟩
  rw [mapped] at cap ⊢
  unfold Body.checkBudget at cap ⊢
  split at cap <;> try contradiction
  split at cap <;> try contradiction
  have le := Nat.mul_le_mul_left ix.fields.length (Nat.le_add_left m.batch.rowCount prior)
  simp only [Nat.zero_add, ite_eq_right (by omega : ¬ m.batch.rowCount > limits.observation.totalRows),
    ite_eq_right (by omega : ¬ ix.fields.length * m.batch.rowCount > limits.observation.totalCells)]

private theorem fresh {prior : Nat} {y : Mixed.Result}
    (h : readBlock limits input ix prior b = .ok y) : readBlock limits input ix 0 b = .ok y := by
  rw [readBlock, bind_iff] at h ⊢
  obtain ⟨c, tag, h⟩ := h
  refine ⟨c, tag, ?_⟩
  cases c <;> simp only [readWith, mapped] at h ⊢
  · exact File.fresh h
  · exact compressed_fresh h
  · exact compressed_fresh h

private theorem fresh_visit {mode : Mixed.File.Mode} {prior : Nat} {y : Mixed.Result}
    (h : visit mode limits input ix prior b = .ok y) : visit mode limits input ix 0 b = .ok y := by
  unfold visit at h ⊢
  rw [bind_iff] at h ⊢
  obtain ⟨z, one, rest⟩ := h
  exact ⟨z, fresh one, rest⟩

end Silmaril.Proofs.Formats.Feather.V2.Decimal128.Mixed.Dispatch
