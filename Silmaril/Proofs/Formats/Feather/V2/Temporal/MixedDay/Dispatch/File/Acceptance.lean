module

public import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Dispatch.File.Defs
import Silmaril.Formats.Feather.V2.Temporal.Inversion.Lz4.File.Thms
import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Dispatch.Thms
import Silmaril.Proofs.Formats.Feather.V2.Temporal.MixedDay.Dispatch.Record
import Silmaril.Formats.Arrow.FileReader.Thms
import Silmaril.Formats.Arrow.Framing.Thms
import Silmaril.Prelude.Bytes.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.Temporal.MixedDay.Dispatch.File

open Silmaril.Formats.Arrow Silmaril.Formats.Feather.V2.Temporal
open Silmaril.Formats.Feather.V2.Temporal.MixedDay.Dispatch.File
open MixedDay.Lz4.File (Index IndexAt body)
open MixedFlat.Timestamp (Batch)
open MixedDay.Dispatch (Codec RecordAt)

variable {limits : MixedDay.Dispatch.Limits} {input : KBytes} {ix : Index}

-- All alternatives bind the same schema width. The only dependence
-- on prior records is the pair of cumulative budget checks.
private theorem bounds {s : SchemaReader.Schema} {n : Nat} {m raw : KBytes} {t : Batch} {c : Codec}
    (w : RecordAt limits s n m raw t c) :
    n + t.rowCount ≤ limits.observation.totalRows ∧
      s.fields.length * (n + t.rowCount) ≤ limits.observation.totalCells ∧
      raw.len ≤ limits.observation.ipc.bodyBytes := by
  cases c <;> obtain ⟨r⟩ := w <;> rw [r.rows, r.binding.length_eq]
  · exact ⟨r.rowLimit, r.cellLimit, r.physicalLimit⟩
  · exact ⟨r.rowLimit, r.cellLimit, r.physicalLimit⟩
  · exact ⟨r.rowLimit, r.cellLimit, r.wire.physical⟩

private theorem shift {s : SchemaReader.Schema} {n prior : Nat} {m raw : KBytes} {t : Batch} {c : Codec}
    (w : RecordAt limits s n m raw t c)
    (rows : prior + t.rowCount ≤ limits.observation.totalRows)
    (cells : s.fields.length * (prior + t.rowCount) ≤ limits.observation.totalCells) :
    RecordAt limits s prior m raw t c := by
  cases c <;> obtain ⟨r⟩ := w
  all_goals
    rw [r.rows] at rows cells
    rw [r.binding.length_eq] at cells
    exact ⟨{ r with rowLimit := rows, cellLimit := cells }⟩

public theorem block_iff {b : FileBlock} {t : Batch} {prior : Nat}
    (w : IndexAt limits.observation.ipc input ix) (mem : b ∈ ix.blocks) :
    readBlock limits input ix.schema prior b = .ok t ↔
      (∃ c, BlockAt limits input ix.schema b t c ∧ c.Fits (body input b)) ∧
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
      obtain ⟨_, _, _, _, rfl⟩ := (readBody_iff _ _ _ _ _).mp (mapped.mp payload)
      obtain ⟨c, r, fits⟩ := MixedDay.Dispatch.record_iff.mp h
      obtain ⟨rows, cells, _⟩ := bounds r
      have le : 0 + t.rowCount ≤ prior + t.rowCount := by omega
      have single := shift r (le.trans rows) ((Nat.mul_le_mul_left _ le).trans cells)
      exact ⟨⟨c, ⟨(readEnvelope_iff _ _ _ _ w.span.source).mp (mapped.mp header), single⟩, fits⟩,
        rows, w.binding.length_eq ▸ cells⟩
  · rintro ⟨⟨c, ⟨header, r⟩, fits⟩, rows, cells⟩
    obtain ⟨_, align, minSize, padded, bodyAlign, inside⟩ := w.fits.block_range mem
    have env := (readEnvelope_iff _ _ _ _ w.span.source).mpr header
    have size : 8 + (b.metadataLength - 8) = b.metadataLength := by omega
    have extent := w.span.extent
    have cap := (bounds r).2.2
    rw [body, KBytes.len_slice] at cap
    have raw := (readBody_iff limits.observation.ipc input (b.offset + b.metadataLength)
      b.bodyLength (body input b)).mpr ⟨by omega, bodyAlign, cap, inside.trans (by omega), rfl⟩
    have shifted := shift r rows (w.binding.length_eq.symm ▸ cells)
    have decoded := MixedDay.Dispatch.record_iff.mpr ⟨c, shifted, fits⟩
    simp [readBlock, env, size, raw, decoded, Except.mapError, bind, Except.bind]

-- An empty suffix performs no checks. Its incoming budgets are valid
-- at the beginning of the file and after each successful block.
private theorem blocks (w : IndexAt limits.observation.ipc input ix)
    {bs : List FileBlock} {ts : List Batch} {i prior : Nat} (sub : bs ⊆ ix.blocks)
    (rows : prior ≤ limits.observation.totalRows)
    (cells : ix.fields.length * prior ≤ limits.observation.totalCells) :
    readBlocks limits input ix.schema i prior bs = .ok ts ↔
      List.Forall₂ (fun b t => ∃ c, BlockAt limits input ix.schema b t c) bs ts ∧
        SourcesFit limits input ix.schema bs ∧ prior + (ts.map Batch.rowCount).sum ≤ limits.observation.totalRows ∧
          ix.fields.length * (prior + (ts.map Batch.rowCount).sum) ≤ limits.observation.totalCells := by
  induction bs generalizing ts prior i with
  | nil =>
    constructor
    · intro h
      cases Except.ok.inj h
      exact ⟨.nil, by simp [SourcesFit], rows, cells⟩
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
      obtain ⟨⟨c, r, compact⟩, nextRows, nextCells⟩ := (block_iff w mem).mp (mapped.mp first)
      obtain ⟨rs, small, totalRows, totalCells⟩ := (ih tail nextRows nextCells).mp more
      simp only [List.map_cons, List.sum_cons, ← Nat.add_assoc]
      refine ⟨.cons ⟨c, r⟩ rs, ?_, totalRows, totalCells⟩
      intro x hx u tag other
      rcases List.mem_cons.mp hx with eq | hx
      · subst x
        have same := Except.ok.inj ((MixedDay.Dispatch.codec other.2).symm.trans (MixedDay.Dispatch.codec r.2))
        exact same.symm ▸ compact
      · exact small x hx u tag other
    · rintro ⟨rs, compact, totalRows, totalCells⟩
      cases rs with
      | @cons _ t _ rest r more =>
        simp only [List.map_cons, List.sum_cons, ← Nat.add_assoc] at totalRows totalCells
        have le := Nat.le_add_right (prior + t.rowCount) (rest.map Batch.rowCount).sum
        have nextRows := le.trans totalRows
        have nextCells := (Nat.mul_le_mul_left _ le).trans totalCells
        obtain ⟨c, r⟩ := r
        have one := (block_iff w mem).mpr ⟨⟨c, r, compact b List.mem_cons_self t c r⟩, nextRows, nextCells⟩
        have small : SourcesFit limits input ix.schema bs := fun x hx => compact x (List.mem_cons_of_mem _ hx)
        have all := (ih (i := i + 1) tail nextRows nextCells).mpr ⟨more, small, totalRows, totalCells⟩
        simp [readBlocks, one, all, Except.mapError, bind, Except.bind, pure, Except.pure]

public theorem read_iff {result : MixedDay.Reader.Result} :
    MixedDay.Dispatch.File.read limits input = .ok result ↔
      ∃ w : FileAt limits input result.schema result.storage, SourcesFit limits input result.schema w.blocks := by
  constructor
  · intro h
    obtain ⟨ix, checked, h⟩ := step h
    obtain ⟨ts, visited, h⟩ := step h
    cases Except.ok.inj h
    obtain ⟨w⟩ := Inversion.Lz4.File.index_iff.mp (mapped.mp checked)
    obtain ⟨records, compact, rows, cells⟩ :=
      (blocks w (fun _ h => h) (Nat.zero_le _) (by simp)).mp visited
    exact ⟨⟨ix.blocks, w, records, by simpa using rows, by simpa using cells⟩, compact⟩
  · rintro ⟨w, compact⟩
    have checked := Inversion.Lz4.File.index_iff.mpr ⟨w.index⟩
    have all := (blocks (i := 0) w.index (fun _ h => h) (Nat.zero_le _) (by simp)).mpr
      ⟨w.records, compact, by simpa using w.rowLimit, by simpa using w.cellLimit⟩
    simp [MixedDay.Dispatch.File.read, checked, all, Except.mapError, bind, Except.bind, pure, Except.pure]

public theorem indexed_iff {i : Nat} {result : MixedDay.Reader.Result} :
    readAt limits input i = .ok result ↔
      ∃ (ix : Index) (b : FileBlock) (t : Batch),
        Nonempty (IndexAt limits.observation.ipc input ix) ∧ ix.blocks[i]? = some b ∧
        (∃ c, BlockAt limits input ix.schema b t c ∧ c.Fits (body input b)) ∧
        result = ⟨ix.schema, ⟨ix.fields, [t]⟩⟩ := by
  constructor
  · intro h
    obtain ⟨ix, checked, h⟩ := step h
    cases pos : ix.blocks[i]? with
    | none => simp [pos] at h
    | some b =>
      rw [pos] at h
      obtain ⟨t, selected, h⟩ := step h
      obtain ⟨w⟩ := Inversion.Lz4.File.index_iff.mp (mapped.mp checked)
      obtain ⟨r, _⟩ := (block_iff w (List.mem_of_getElem? pos)).mp (mapped.mp selected)
      exact ⟨ix, b, t, ⟨w⟩, pos, r, (Except.ok.inj h).symm⟩
  · rintro ⟨ix, b, t, ⟨w⟩, pos, ⟨c, r, fits⟩, rfl⟩
    have checked := Inversion.Lz4.File.index_iff.mpr ⟨w⟩
    obtain ⟨rows, cells, _⟩ := bounds r.2
    have one := (block_iff (prior := 0) w (List.mem_of_getElem? pos)).mpr
      ⟨⟨c, r, fits⟩, rows, w.binding.length_eq ▸ cells⟩
    simp [readAt, checked, pos, one, Except.mapError, bind, Except.bind, pure, Except.pure]

public theorem batch {schema : SchemaReader.Schema} {storage : MixedFlat.Timestamp.Stream}
    (w : FileAt limits input schema storage) (fits : SourcesFit limits input schema w.blocks)
    (j : Nat) (hj : j < storage.batches.length) :
    readAt limits input j = .ok ⟨schema, ⟨storage.fields, [storage.batches[j]]⟩⟩ := by
  have hi := w.records.length_eq.symm ▸ hj
  obtain ⟨c, r⟩ := w.records.get hi hj
  have small := fits _ (List.get_mem w.blocks ⟨j, hi⟩) _ c r
  exact indexed_iff.mpr ⟨_, _, _, ⟨w.index⟩, List.getElem?_eq_getElem hi, ⟨c, r, small⟩, rfl⟩

end Silmaril.Proofs.Formats.Feather.V2.Temporal.MixedDay.Dispatch.File
