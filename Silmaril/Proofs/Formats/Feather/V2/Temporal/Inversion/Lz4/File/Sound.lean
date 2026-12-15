module

public import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Lz4.File.Defs
import Silmaril.Formats.Feather.V2.Temporal.Inversion.MixedDay.Thms
import Silmaril.Formats.Feather.V2.Temporal.Inversion.Lz4.Thms
import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Reader.Thms
import Silmaril.Formats.Arrow.FileReader.Thms
import Silmaril.Formats.Arrow.Framing.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.Temporal.Inversion.Lz4.File

open Silmaril.Formats.Arrow Silmaril.Formats.Feather.V2.Temporal
open Silmaril.Formats.Feather.V2.Temporal.MixedDay.Lz4.File
open MixedFlat.Timestamp (Batch)

private theorem step {α β ε : Type} {x : Except ε α} {k : α → Except ε β} {y : β}
    (h : (x >>= k) = .ok y) : ∃ a, x = .ok a ∧ k a = .ok y := by
  cases x with
  | error => contradiction
  | ok a => exact ⟨a, rfl, h⟩

private theorem unmap {α ε δ : Type} {x : Except ε α} {wrap : ε → δ} {a : α}
    (h : x.mapError wrap = .ok a) : x = .ok a := by
  cases x <;> cases h
  rfl

variable {limits : ObservationLimits} {codec : BodyCompression.Lz4Frame.Limits}
  {input : KBytes} {ix : Index}

public theorem index {ipc : Limits} (h : readIndex ipc input = .ok ix) :
    Nonempty (IndexAt ipc input ix) := by
  unfold readIndex at h
  obtain ⟨span, spanRead, h⟩ := step h
  obtain ⟨footer, footerRead, h⟩ := step h
  obtain ⟨env, envRead, h⟩ := step h
  cases env with
  | eos => contradiction
  | metadata size =>
    dsimp only at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i fits
    obtain ⟨marker, tail, h⟩ := step h
    cases marker with
    | metadata => contradiction
    | eos =>
      obtain ⟨schema, embedded, h⟩ := step h
      split at h <;> try contradiction
      rename_i same
      split at h <;> try contradiction
      rename_i little
      split at h <;> try contradiction
      obtain ⟨fields, bound, h⟩ := step h
      cases Except.ok.inj h
      cases not_not.mp same
      have fs := MixedDay.Reader.bindings.mp (unmap bound)
      obtain ⟨start, padding, stop, length, domain, _, _⟩ :=
        FileReader.readFooterSpan_verified (unmap spanRead)
      obtain ⟨footerAt⟩ := Inversion.MixedDay.footer (not_not.mp little) fs (unmap footerRead)
      exact ⟨{
        span := span, leading := start, padding := padding, trailing := stop,
        lengthWord := length, signedLength := domain, footer := footerAt,
        schemaSize := size, schemaPrefix := (readEnvelope_iff _ _ _ _ span.source).mp (unmap envRead),
        message := Inversion.MixedDay.schema_message (not_not.mp little) fs (unmap embedded),
        binding := fs, fits := not_not.mp fits,
        marker := (readEnvelope_iff _ _ _ _ span.source).mp (unmap tail) }⟩

-- Keep the cumulative bounds for the traversal and weaken only the standalone witness.
private theorem block {b : FileBlock} {t : Batch} {prior : Nat}
    (w : IndexAt limits.ipc input ix)
    (h : readBlock limits codec input ix.schema prior b = .ok t) :
    Nonempty (BlockAt limits codec input ix.schema b t) ∧
      BodyCompression.Internal.compactSource 32 (body input b) = true ∧
      prior + t.rowCount ≤ limits.totalRows ∧
      ix.fields.length * (prior + t.rowCount) ≤ limits.totalCells := by
  unfold readBlock at h
  obtain ⟨env, header, h⟩ := step h
  cases env with
  | eos => contradiction
  | metadata size =>
    dsimp only at h
    split at h <;> try contradiction
    have extent : size = b.metadataLength - 8 := by omega
    subst size
    obtain ⟨raw, payload, h⟩ := step h
    obtain ⟨_, _, _, _, rfl⟩ := (readBody_iff _ _ _ _ _).mp (unmap payload)
    obtain ⟨⟨r⟩, compact⟩ := Inversion.Lz4.record_iff.mp h
    have width := w.binding.length_eq.symm.trans r.binding.length_eq
    have le : 0 + r.record.rowCount ≤ prior + r.record.rowCount := by omega
    let single : MixedDay.Lz4.RecordAt limits codec ix.schema 0 _ _ t :=
      { r with rowLimit := le.trans r.rowLimit,
               cellLimit := (Nat.mul_le_mul_left _ le).trans r.cellLimit }
    exact ⟨⟨⟨(readEnvelope_iff _ _ _ _ w.span.source).mp (unmap header), single⟩⟩, compact,
      by rw [r.rows]; exact r.rowLimit, by rw [width, r.rows]; exact r.cellLimit⟩

-- The empty suffix performs no budget checks. Its incoming bounds hold
-- at the start (prior = 0) and after each successful block.
private theorem blocks (w : IndexAt limits.ipc input ix)
    {bs : List FileBlock} {ts : List Batch} {i prior : Nat}
    (rows : prior ≤ limits.totalRows) (cells : ix.fields.length * prior ≤ limits.totalCells)
    (h : readBlocks limits codec input ix.schema i prior bs = .ok ts) :
    List.Forall₂ (fun b t => Nonempty (BlockAt limits codec input ix.schema b t)) bs ts ∧
      Compact input bs ∧ prior + (ts.map Batch.rowCount).sum ≤ limits.totalRows ∧
        ix.fields.length * (prior + (ts.map Batch.rowCount).sum) ≤ limits.totalCells := by
  induction bs generalizing ts i prior with
  | nil =>
    cases Except.ok.inj h
    exact ⟨.nil, by simp [Compact], rows, cells⟩
  | cons b bs ih =>
    obtain ⟨t, first, h⟩ := step h
    obtain ⟨rest, more, h⟩ := step h
    cases Except.ok.inj h
    obtain ⟨r, compact, nextRows, nextCells⟩ := block w (unmap first)
    obtain ⟨rs, small, totalRows, totalCells⟩ := ih nextRows nextCells more
    simp only [List.map_cons, List.sum_cons, ← Nat.add_assoc]
    refine ⟨.cons r rs, ?_, totalRows, totalCells⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | mem
    · exact compact
    · exact small x mem

public theorem sound {result : MixedDay.Reader.Result}
    (h : MixedDay.Lz4.File.read limits codec input = .ok result) :
    ∃ w : FileAt limits codec input result.schema result.storage, Compact input w.blocks := by
  obtain ⟨ix, checked, h⟩ := step h
  obtain ⟨ts, visited, h⟩ := step h
  cases Except.ok.inj h
  obtain ⟨w⟩ := index checked
  obtain ⟨records, compact, rows, cells⟩ := blocks w (Nat.zero_le _) (by simp) visited
  exact ⟨⟨ix.blocks, w, records, by simpa using rows, by simpa using cells⟩, compact⟩

public theorem indexed {i : Nat} {result : MixedDay.Reader.Result}
    (h : readAt limits codec input i = .ok result) :
    ∃ (ix : Index) (b : FileBlock) (t : Batch),
      Nonempty (IndexAt limits.ipc input ix) ∧ ix.blocks[i]? = some b ∧
      Nonempty (BlockAt limits codec input ix.schema b t) ∧
      BodyCompression.Internal.compactSource 32 (body input b) = true ∧
      result = ⟨ix.schema, ⟨ix.fields, [t]⟩⟩ := by
  obtain ⟨ix, checked, h⟩ := step h
  cases pos : ix.blocks[i]? with
  | none => simp [pos] at h
  | some b =>
    rw [pos] at h
    obtain ⟨t, selected, h⟩ := step h
    obtain ⟨w⟩ := index checked
    obtain ⟨r, compact, _⟩ := block w (unmap selected)
    exact ⟨ix, b, t, ⟨w⟩, pos, r, compact, (Except.ok.inj h).symm⟩

end Silmaril.Proofs.Formats.Feather.V2.Temporal.Inversion.Lz4.File
