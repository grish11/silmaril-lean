module

public import Silmaril.Formats.Feather.V2.Temporal.Duration.Mixed.File.Defs
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Duration.Mixed.File.Index
import Silmaril.Formats.Feather.V2.Temporal.Duration.Mixed.Thms
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Duration.Mixed.Record
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Date64.Mixed.Record
import Silmaril.Formats.Arrow.FileReader.Thms
import Silmaril.Formats.Arrow.Framing.Thms
import Silmaril.Prelude.Bytes.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.Temporal.Duration.Mixed.File

open Silmaril.Formats.Arrow Silmaril.Formats.Feather.V2.Temporal
open Silmaril.Formats.Feather.V2.Temporal.Duration
open Silmaril.Formats.Feather.V2.Temporal.Duration.Mixed.File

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

/-- Changing the prior rows only affects the aggregate budget check. -/
private theorem fresh {prior : Nat} {y : Mixed.Result}
    (h : readBlock limits input ix prior b = .ok y) : readBlock limits input ix 0 b = .ok y := by
  unfold readBlock at h ⊢
  rw [Date64.Mixed.bind_iff] at h ⊢
  obtain ⟨env, prefixRead, h⟩ := h
  refine ⟨env, prefixRead, ?_⟩
  cases env <;> try contradiction
  rename_i size
  dsimp only at h ⊢
  by_cases bad : 8 + size ≠ b.metadataLength
  · rw [ite_eq_left bad] at h; contradiction
  rw [ite_eq_right bad, Date64.Mixed.bind_iff] at h ⊢
  obtain ⟨body, raw, h⟩ := h
  refine ⟨body, raw, ?_⟩
  rw [Date64.Mixed.bind_iff] at h ⊢
  obtain ⟨⟨header, len⟩, messageRead, h⟩ := h
  refine ⟨⟨header, len⟩, messageRead, ?_⟩
  cases header <;> try contradiction
  rename_i batch
  dsimp only at h ⊢
  rw [Date64.Mixed.bind_iff] at h ⊢
  obtain ⟨⟨⟩, cap, rest⟩ := h
  refine ⟨(), ?_, rest⟩
  rw [Date64.Mixed.mapped] at cap ⊢
  unfold Body.checkBudget at cap ⊢
  split at cap <;> try contradiction
  split at cap <;> try contradiction
  have le := Nat.mul_le_mul_left ix.fields.length (Nat.le_add_left batch.rowCount prior)
  simp only [Nat.zero_add, ite_eq_right (by omega : ¬ batch.rowCount > limits.totalRows),
    ite_eq_right (by omega : ¬ ix.fields.length * batch.rowCount > limits.totalCells)]

private theorem visited {bs : List FileBlock} {ys : List Mixed.Result} {prior : Nat}
    (h : readBlocks limits input ix i prior bs = .ok ys) :
    List.Forall₂ (fun b y => readBlock limits input ix 0 b = .ok y) bs ys := by
  induction bs generalizing i prior ys with
  | nil => cases Except.ok.inj h; exact .nil
  | cons b bs ih =>
    rw [readBlocks, Date64.Mixed.bind_iff] at h
    obtain ⟨y, one, h⟩ := h
    obtain ⟨tail, more, eq⟩ := (Date64.Mixed.bind_iff ..).mp h
    cases Except.ok.inj eq
    exact .cons (fresh ((Date64.Mixed.mapped ..).mp one)) (ih more)

public theorem read_indexed {out : Table} (h : read limits input = .ok out) :
    readAt limits input i = .ok out.batches[i]? := by
  obtain ⟨ix, idx, h⟩ := (Date64.Mixed.bind_iff ..).mp h
  obtain ⟨ys, all, eq⟩ := (Date64.Mixed.bind_iff ..).mp h
  cases Except.ok.inj eq
  have rs := visited all
  have len := rs.length_eq
  simp only [readAt, idx, bind, Except.bind]
  by_cases hi : i < ix.blocks.length
  · have hj : i < ys.length := hi.trans_eq len
    have one := rs.get hi hj
    simp only [List.get_eq_getElem] at one
    simp [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.mapM, one, Except.mapError]
  · rw [List.getElem?_eq_none (by omega : ix.blocks.length ≤ i),
      List.getElem?_eq_none (by omega : ys.length ≤ i)]
    rfl

public theorem short_duration (w : IndexAt limits.ipc input ix) (pos : ix.blocks[i]? = some b)
    (env : EnvelopeWire limits.ipc input.toList b.offset (.metadata (b.metadataLength - 8)))
    (r : Mixed.LayoutAt limits.ipc (input.slice 16 w.schemaSize) (DateFile.metadataSlice input b)
      (DateFile.bodySlice input b))
    {j : Nat} {name : String} {u : Duration.TimeUnit} {g : MixedFlat.Group r.batch.rowCount} {bm data : Buffer}
    (field : r.fields[j]? = some ⟨name, .duration u⟩) (group : r.assignment.groups[j]? = some g)
    (pair : g.buffers = [bm, data]) (short : data.length < 8 * r.batch.rowCount) :
    (¬ ∃ y, readAt limits input i = .ok y) ∧ (¬ ∃ out, read limits input = .ok out) := by
  have cap := r.size
  rw [DateFile.bodySlice, KBytes.len_slice] at cap
  have bad := Mixed.short_duration (prior := 0) r field group pair short
  rw [← block_eq w (List.mem_of_getElem? pos) env cap 0] at bad
  have fail : ¬ ∃ y, readAt limits input i = .ok y := by
    rintro ⟨y, h⟩
    cases e : readBlock limits input ix 0 b with
    | error _ => simp [readAt, index w, pos, Option.mapM, e, Except.mapError, bind, Except.bind] at h
    | ok result => exact bad ⟨result, e⟩
  exact ⟨fail, fun ⟨_, success⟩ => fail ⟨_, read_indexed success⟩⟩

end Silmaril.Proofs.Formats.Feather.V2.Temporal.Duration.Mixed.File
