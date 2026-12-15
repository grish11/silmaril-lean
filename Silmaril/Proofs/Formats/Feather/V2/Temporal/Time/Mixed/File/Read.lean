module

public import Silmaril.Formats.Feather.V2.Temporal.Time.Mixed.File.Defs
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Time.Mixed.File.Index
import Silmaril.Formats.Feather.V2.Temporal.Time.Mixed.Thms
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Time.Mixed.Record
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Date64.Mixed.Record
import Silmaril.Formats.Arrow.FileReader.Thms
import Silmaril.Formats.Arrow.Framing.Thms
import Silmaril.Prelude.Bytes.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.Temporal.Time.Mixed.File

open Silmaril.Formats.Arrow Silmaril.Formats.Feather.V2.Temporal
open Silmaril.Formats.Feather.V2.Temporal.Time
open Silmaril.Formats.Feather.V2.Temporal.Time.Mixed.File

variable {limits : ObservationLimits} {input : KBytes} {ix : Index}

variable {b : FileBlock} {x : Batch} {i : Nat}

public theorem block_eq (w : IndexAt limits.ipc input ix) (mem : b ∈ ix.blocks)
    (env : EnvelopeWire limits.ipc input.toList b.offset (.metadata (b.metadataLength - 8)))
    (cap : b.bodyLength ≤ limits.ipc.bodyBytes) (prior : Nat) :
    readBlock limits input ix prior b =
      Mixed.readRecord limits (input.slice 16 w.schemaSize) (DateFile.metadataSlice input b)
        (DateFile.bodySlice input b) prior := by
  obtain ⟨_, align, size, pad, bodyAlign, inside⟩ := w.fits.block_range mem
  have prefixOk := (readEnvelope_iff _ _ _ _ w.span.source).mpr env
  have extent := w.span.extent
  have raw := (readBody_iff limits.ipc input (b.offset + b.metadataLength)
    b.bodyLength (DateFile.bodySlice input b)).mpr
    ⟨by omega, bodyAlign, cap, inside.trans (by omega), rfl⟩
  have headerSize : 8 + (b.metadataLength - 8) = b.metadataLength := by omega
  simp only [readBlock, prefixOk, headerSize, raw, Mixed.readRecord,
    Mixed.read_schema w.message,
    ne_eq, not_true_eq_false, ↓reduceIte, Except.mapError, bind, Except.bind, pure, Except.pure]
  rfl

public theorem block_iff (w : IndexAt limits.ipc input ix) (mem : b ∈ ix.blocks)
    (r : BlockAt w b x) (prior : Nat) (y : Mixed.Result) :
    readBlock limits input ix prior b = .ok y ↔ Budget limits ix (prior + x.rows) ∧ Observed ix x y := by
  have cap := r.record.size
  rw [DateFile.bodySlice, KBytes.len_slice] at cap
  have schema := Except.ok.inj ((Mixed.read_schema r.record.header).symm.trans
    (Mixed.read_schema w.message))
  rw [block_eq w mem r.envelope cap, Mixed.read_iff r.record, schema, r.rows, r.slots]
  simp only [Budget, Observed, and_assoc]

public theorem absent_iff (w : IndexAt limits.ipc input ix) :
    readAt limits input i = .ok none ↔ ix.blocks[i]? = none := by
  simp only [readAt, index w, bind, Except.bind]
  cases ix.blocks[i]? with
  | none => simp [Option.mapM, pure, Except.pure]
  | some b => cases h : readBlock limits input ix 0 b <;>
      simp [Option.mapM, h, Except.mapError]

public theorem indexed_iff (w : IndexAt limits.ipc input ix) (pos : ix.blocks[i]? = some b)
    (r : BlockAt w b x) (y : Mixed.Result) :
    readAt limits input i = .ok (some y) ↔ Budget limits ix x.rows ∧ Observed ix x y := by
  have one := block_iff w (List.mem_of_getElem? pos) r 0 y
  rw [Nat.zero_add] at one
  rw [← one]
  cases h : readBlock limits input ix 0 b <;>
    simp [readAt, index w, pos, Option.mapM, h, Except.mapError, bind, Except.bind]

private theorem exists_batch (x : Batch) :
    (∃ y, Observed ix x y) ↔ x.valid := by
  rw [Batch.valid, ← exists_columns]
  constructor
  · rintro ⟨y, _, _, h⟩; exact ⟨y.columns, h⟩
  · rintro ⟨cs, h⟩; exact ⟨⟨ix.fields, x.rows, cs⟩, rfl, rfl, h⟩

public theorem indexed_accepted_iff (w : IndexAt limits.ipc input ix) (pos : ix.blocks[i]? = some b)
    (r : BlockAt w b x) :
    (∃ y, readAt limits input i = .ok (some y)) ↔ Budget limits ix x.rows ∧ x.valid := by
  simp only [indexed_iff w pos r, exists_and_left, exists_batch]

private theorem blocks_iff (w : IndexAt limits.ipc input ix) {bs : List FileBlock} {xs : List Batch}
    (rs : List.Forall₂ (fun b x => Nonempty (BlockAt w b x)) bs xs)
    (sub : bs ⊆ ix.blocks) (i prior : Nat) (start : Budget limits ix prior) (ys : List Mixed.Result) :
    readBlocks limits input ix i prior bs = .ok ys ↔
      Budget limits ix (prior + (xs.map Batch.rows).sum) ∧ List.Forall₂ (Observed ix) xs ys := by
  induction rs generalizing i prior ys with
  | nil => cases ys <;> simp [readBlocks, start]
  | @cons b x bs xs r more ih =>
    obtain ⟨r⟩ := r
    have first := block_iff w (sub List.mem_cons_self) r prior
    have rest := ih (fun _ h => sub (List.mem_cons_of_mem _ h)) (i + 1) (prior + x.rows)
    rw [readBlocks, Date64.Mixed.bind_iff]
    simp only [Date64.Mixed.mapped, first, Date64.Mixed.bind_iff, pure, Except.pure, Except.ok.injEq,
      List.map_cons, List.sum_cons, ← Nat.add_assoc]
    constructor
    · rintro ⟨y, ⟨cap, obs⟩, tail, read, rfl⟩
      rw [obs.2.1] at read
      obtain ⟨total, all⟩ := (rest cap tail).mp read
      exact ⟨total, .cons obs all⟩
    · rintro ⟨total, all⟩
      have le := Nat.le_add_right (prior + x.rows) (xs.map Batch.rows).sum
      have cap : Budget limits ix (prior + x.rows) :=
        ⟨le.trans total.1, (Nat.mul_le_mul_left _ le).trans total.2⟩
      cases all with
      | cons obs tail =>
        refine ⟨_, ⟨cap, obs⟩, _, ?_, rfl⟩
        rw [obs.2.1]
        exact (rest cap _).mpr ⟨total, tail⟩

variable {xs : List Batch}

public theorem whole_iff (w : IndexAt limits.ipc input ix) (rs : Records w xs) (out : Table) :
    read limits input = .ok out ↔ Budget limits ix (xs.map Batch.rows).sum ∧
      out.fields = ix.fields ∧ List.Forall₂ (Observed ix) xs out.batches := by
  have all := blocks_iff w rs (fun _ h => h) 0 0 (by simp [Budget])
  rw [Mixed.File.read, index w]
  change (readBlocks limits input ix 0 0 ix.blocks >>= fun ys => Except.ok (Table.mk ix.fields ys)) =
    .ok out ↔ _
  rw [Date64.Mixed.bind_iff]
  simp only [all, Nat.zero_add, Except.ok.injEq]
  constructor
  · rintro ⟨_, ⟨cap, obs⟩, rfl⟩; exact ⟨cap, rfl, obs⟩
  · rintro ⟨cap, eq, obs⟩; exact ⟨out.batches, ⟨cap, obs⟩, by rw [← eq]⟩

private theorem exists_batches (xs : List Batch) :
    (∃ ys, List.Forall₂ (Observed ix) xs ys) ↔ ∀ x ∈ xs, x.valid := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.forall_mem_cons, ← exists_batch (ix := ix), ← ih]
    constructor
    · rintro ⟨_, h⟩; cases h with | cons a b => exact ⟨⟨_, a⟩, ⟨_, b⟩⟩
    · rintro ⟨⟨_, a⟩, ⟨_, b⟩⟩; exact ⟨_, .cons a b⟩

public theorem whole_accepted_iff (w : IndexAt limits.ipc input ix) (rs : Records w xs) :
    (∃ out, read limits input = .ok out) ↔
      Budget limits ix (xs.map Batch.rows).sum ∧ ∀ x ∈ xs, x.valid := by
  simp only [whole_iff w rs, ← exists_batches (ix := ix)]
  constructor
  · rintro ⟨out, cap, _, obs⟩; exact ⟨cap, out.batches, obs⟩
  · rintro ⟨cap, ys, obs⟩; exact ⟨⟨ix.fields, ys⟩, cap, rfl, obs⟩

private theorem batch_le (mem : x ∈ xs) : x.rows ≤ (xs.map Batch.rows).sum := by
  induction xs with
  | nil => cases mem
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp mem with rfl | tail
    · exact Nat.le_add_right ..
    · exact (ih tail).trans (Nat.le_add_left ..)

public theorem read_indexed (w : IndexAt limits.ipc input ix) (rs : Records w xs)
    {out : Table} (h : read limits input = .ok out) :
    readAt limits input i = .ok out.batches[i]? := by
  obtain ⟨cap, _, obs⟩ := (whole_iff w rs out).mp h
  unfold Records at rs
  have len := rs.length_eq.trans obs.length_eq
  by_cases hi : i < ix.blocks.length
  · have hx := hi.trans_eq rs.length_eq
    have hy := hi.trans_eq len
    obtain ⟨r⟩ := rs.get hi hx
    have le := batch_le (List.getElem_mem hx)
    rw [List.getElem?_eq_getElem hy]
    exact (indexed_iff w (List.getElem?_eq_getElem hi) r _).mpr
      ⟨⟨le.trans cap.1, (Nat.mul_le_mul_left _ le).trans cap.2⟩, obs.get hx hy⟩
  · rw [List.getElem?_eq_none (by omega : out.batches.length ≤ i)]
    exact (absent_iff w).mpr (List.getElem?_eq_none (by omega))

end Silmaril.Proofs.Formats.Feather.V2.Temporal.Time.Mixed.File
