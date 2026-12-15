module

public import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Zstd.File.Defs
import Silmaril.Formats.Feather.V2.Temporal.Inversion.Lz4.File.Thms
import Silmaril.Formats.Feather.V2.Temporal.Inversion.Zstd.Thms
import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Zstd.Thms
import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Reader.Thms
import Silmaril.Formats.Arrow.FileReader.Thms
import Silmaril.Formats.Arrow.Framing.Thms
import Silmaril.Prelude.Bytes.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.Temporal.MixedDay.Zstd.File

open Silmaril.Formats.Arrow Silmaril.Formats.Feather.V2.Temporal
open Silmaril.Formats.Feather.V2.Temporal.MixedDay.Zstd.File
open MixedDay.Lz4.File (Index IndexAt body Compact)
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

variable {limits : BodyCompression.Limits} {input : KBytes} {ix : Index}

-- Only the row and cell budgets change when a standalone record is
-- placed after earlier batches. Its physical and logical windows stay fixed.
public theorem block_iff {b : FileBlock} {t : Batch} {prior : Nat}
    (w : IndexAt limits.observation.ipc input ix) (mem : b ∈ ix.blocks) :
    readBlock limits input ix.schema prior b = .ok t ↔
      Nonempty (BlockAt limits input ix.schema b t) ∧
        BodyCompression.Internal.compactSource 32 (body input b) = true ∧
        prior + t.rowCount ≤ limits.observation.totalRows ∧
        ix.fields.length * (prior + t.rowCount) ≤ limits.observation.totalCells := by
  constructor
  · intro h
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
      obtain ⟨⟨r⟩, compact⟩ := Inversion.Zstd.record_iff.mp h
      have width := w.binding.length_eq.symm.trans r.binding.length_eq
      have le : 0 + r.record.rowCount ≤ prior + r.record.rowCount := by omega
      let single : MixedDay.Zstd.RecordAt limits ix.schema 0 _ _ t :=
        { r with rowLimit := le.trans r.rowLimit,
                 cellLimit := (Nat.mul_le_mul_left _ le).trans r.cellLimit }
      exact ⟨⟨⟨(readEnvelope_iff _ _ _ _ w.span.source).mp (unmap header), single⟩⟩, compact,
        by rw [r.rows]; exact r.rowLimit, by rw [width, r.rows]; exact r.cellLimit⟩
  · rintro ⟨⟨r⟩, compact, rows, cells⟩
    obtain ⟨_, align, minSize, padded, bodyAlign, inside⟩ := w.fits.block_range mem
    have env := (readEnvelope_iff _ _ _ _ w.span.source).mpr r.envelope
    have size : 8 + (b.metadataLength - 8) = b.metadataLength := by omega
    have extent := w.span.extent
    have cap := r.record.wire.physical
    rw [body, KBytes.len_slice] at cap
    have raw := (readBody_iff limits.observation.ipc input (b.offset + b.metadataLength)
      b.bodyLength (body input b)).mpr ⟨by omega, bodyAlign, cap, inside.trans (by omega), rfl⟩
    have width := r.record.binding.length_eq.symm.trans w.binding.length_eq
    let shifted : MixedDay.Zstd.RecordAt limits ix.schema prior _ _ t :=
      { r.record with rowLimit := by rwa [← r.record.rows],
                      cellLimit := by rwa [width, ← r.record.rows] }
    have decoded := Inversion.Zstd.record_iff.mpr ⟨⟨shifted⟩, compact⟩
    simp [readBlock, env, size, raw, decoded, Except.mapError, bind, Except.bind]

-- An empty suffix performs no checks. Its incoming budgets are valid
-- at the beginning of the file and after each successful block.
private theorem blocks (w : IndexAt limits.observation.ipc input ix)
    {bs : List FileBlock} {ts : List Batch} {i prior : Nat} (sub : bs ⊆ ix.blocks)
    (rows : prior ≤ limits.observation.totalRows)
    (cells : ix.fields.length * prior ≤ limits.observation.totalCells) :
    readBlocks limits input ix.schema i prior bs = .ok ts ↔
      List.Forall₂ (fun b t => Nonempty (BlockAt limits input ix.schema b t)) bs ts ∧
        Compact input bs ∧ prior + (ts.map Batch.rowCount).sum ≤ limits.observation.totalRows ∧
          ix.fields.length * (prior + (ts.map Batch.rowCount).sum) ≤ limits.observation.totalCells := by
  induction bs generalizing ts prior i with
  | nil =>
    constructor
    · intro h
      cases Except.ok.inj h
      exact ⟨.nil, by simp [Compact], rows, cells⟩
    · rintro ⟨rs, _⟩
      cases rs
      rfl
  | cons b bs ih =>
    have mem := sub List.mem_cons_self
    have tail : bs ⊆ ix.blocks := fun _ h => sub (List.mem_cons_of_mem _ h)
    constructor
    · intro h
      obtain ⟨t, first, h⟩ := step h
      obtain ⟨rest, more, h⟩ := step h
      cases Except.ok.inj h
      obtain ⟨r, compact, nextRows, nextCells⟩ := (block_iff w mem).mp (unmap first)
      obtain ⟨rs, small, totalRows, totalCells⟩ := (ih tail nextRows nextCells).mp more
      simp only [List.map_cons, List.sum_cons, ← Nat.add_assoc]
      exact ⟨.cons r rs, by simpa [Compact] using And.intro compact small, totalRows, totalCells⟩
    · rintro ⟨rs, compact, totalRows, totalCells⟩
      cases rs with
      | @cons _ t _ rest r more =>
        simp only [List.map_cons, List.sum_cons, ← Nat.add_assoc] at totalRows totalCells
        have le := Nat.le_add_right (prior + t.rowCount) (rest.map Batch.rowCount).sum
        have nextRows := le.trans totalRows
        have nextCells := (Nat.mul_le_mul_left _ le).trans totalCells
        have one := (block_iff w mem).mpr ⟨r, compact b List.mem_cons_self, nextRows, nextCells⟩
        have small : Compact input bs := fun x hx => compact x (List.mem_cons_of_mem _ hx)
        have all := (ih (i := i + 1) tail nextRows nextCells).mpr ⟨more, small, totalRows, totalCells⟩
        simp [readBlocks, one, all, Except.mapError, bind, Except.bind, pure, Except.pure]

public theorem read_iff {result : MixedDay.Reader.Result} :
    MixedDay.Zstd.File.read limits input = .ok result ↔
      ∃ w : FileAt limits input result.schema result.storage, Compact input w.blocks := by
  constructor
  · intro h
    obtain ⟨ix, checked, h⟩ := step h
    obtain ⟨ts, visited, h⟩ := step h
    cases Except.ok.inj h
    obtain ⟨w⟩ := Inversion.Lz4.File.index_iff.mp (unmap checked)
    obtain ⟨records, compact, rows, cells⟩ :=
      (blocks w (fun _ h => h) (Nat.zero_le _) (by simp)).mp visited
    exact ⟨⟨ix.blocks, w, records, by simpa using rows, by simpa using cells⟩, compact⟩
  · rintro ⟨w, compact⟩
    have checked := Inversion.Lz4.File.index_iff.mpr ⟨w.index⟩
    have all := (blocks (i := 0) w.index (fun _ h => h) (Nat.zero_le _) (by simp)).mpr
      ⟨w.records, compact, by simpa using w.rowLimit, by simpa using w.cellLimit⟩
    simp [MixedDay.Zstd.File.read, checked, all, Except.mapError, bind, Except.bind, pure, Except.pure]

public theorem indexed_iff {i : Nat} {result : MixedDay.Reader.Result} :
    readAt limits input i = .ok result ↔
      ∃ (ix : Index) (b : FileBlock) (t : Batch),
        Nonempty (IndexAt limits.observation.ipc input ix) ∧ ix.blocks[i]? = some b ∧
        Nonempty (BlockAt limits input ix.schema b t) ∧
        BodyCompression.Internal.compactSource 32 (body input b) = true ∧
        result = ⟨ix.schema, ⟨ix.fields, [t]⟩⟩ := by
  constructor
  · intro h
    obtain ⟨ix, checked, h⟩ := step h
    cases pos : ix.blocks[i]? with
    | none => simp [pos] at h
    | some b =>
      rw [pos] at h
      obtain ⟨t, selected, h⟩ := step h
      obtain ⟨w⟩ := Inversion.Lz4.File.index_iff.mp (unmap checked)
      obtain ⟨r, compact, _⟩ := (block_iff w (List.mem_of_getElem? pos)).mp (unmap selected)
      exact ⟨ix, b, t, ⟨w⟩, pos, r, compact, (Except.ok.inj h).symm⟩
  · rintro ⟨ix, b, t, ⟨w⟩, pos, ⟨r⟩, compact, rfl⟩
    have checked := Inversion.Lz4.File.index_iff.mpr ⟨w⟩
    have width := w.binding.length_eq.symm.trans r.record.binding.length_eq
    have one := (block_iff (prior := 0) w (List.mem_of_getElem? pos)).mpr
      ⟨⟨r⟩, compact, by rw [r.record.rows]; exact r.record.rowLimit,
        by rw [width, r.record.rows]; exact r.record.cellLimit⟩
    simp [readAt, checked, pos, one, Except.mapError, bind, Except.bind, pure, Except.pure]

public theorem batch {schema : SchemaReader.Schema} {storage : MixedFlat.Timestamp.Stream}
    (w : FileAt limits input schema storage) (compact : Compact input w.blocks)
    (j : Nat) (hj : j < storage.batches.length) :
    let b := w.blocks[j]'(w.records.length_eq.symm ▸ hj)
    let t := storage.batches[j]
    readAt limits input j = .ok ⟨schema, ⟨storage.fields, [t]⟩⟩ ∧
      ∃ r : BlockAt limits input schema b t, r.record.fields = storage.fields ∧
        ∀ i name, schema.fields[i]? = some ⟨name, true, .date .day⟩ →
          MixedDay.DayRead limits.observation.ipc (MixedDay.Zstd.packed (body input b) r.record.expanded).2
            r.record.assignment.groups t.columns i := by
  have hi := w.records.length_eq.symm ▸ hj
  obtain ⟨r⟩ := w.records.get hi hj
  have small := compact _ (List.get_mem w.blocks ⟨j, hi⟩)
  have fields := (MixedDay.Reader.bindings (i := 0)).mpr w.index.binding
  have same := (MixedDay.Reader.bindings (i := 0)).mpr r.record.binding
  exact ⟨indexed_iff.mpr ⟨_, _, _, ⟨w.index⟩, List.getElem?_eq_getElem hi, ⟨r⟩, small, rfl⟩,
    r, Except.ok.inj (same.symm.trans fields),
    fun _ _ pos => MixedDay.Zstd.day_at r.record small pos⟩

end Silmaril.Proofs.Formats.Feather.V2.Temporal.MixedDay.Zstd.File
