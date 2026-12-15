module

public import Silmaril.Formats.Feather.V2.Decimal128.Mixed.Dispatch.Defs
import all Silmaril.Formats.Feather.V2.Decimal128.Mixed.Dispatch.Reader.Defs
import all Silmaril.Proofs.Formats.Feather.V2.Decimal128.Mixed.Dispatch.Block
import all Silmaril.Proofs.Formats.Feather.V2.Decimal128.Mixed.File.Read
import Silmaril.Formats.Feather.V2.Decimal128.Mixed.Compressed.Thms
import Silmaril.Formats.Feather.V2.Decimal128.Mixed.File.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.Decimal128.Mixed.Dispatch

open Temporal
open Silmaril.Formats.Arrow hiding Limits Error
open Silmaril.Formats.Feather.V2.Temporal Silmaril.Formats.Feather.V2.Decimal128
open Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed.Dispatch (Limits probe compressedTag)
open Silmaril.Formats.Feather.V2.Decimal128.Mixed.Dispatch

variable {limits : Limits} {input : KBytes} {ix : Mixed.File.Index} {e : Entry} {b : FileBlock}
  (w : Mixed.File.IndexAt limits.observation.ipc input ix)

variable {i : Nat} {mode : Mixed.File.Mode}

include w in
public theorem absent_iff :
    readAt mode limits input i = .ok none ↔ ix.blocks[i]? = none := by
  simp only [readAt, Mixed.File.index w, Except.mapError, bind, Except.bind]
  cases ix.blocks[i]? with
  | none => simp [Option.mapM, pure, Except.pure]
  | some b => cases h : visit mode limits input ix 0 b <;> simp [Option.mapM, h]

public theorem indexed_iff (pos : ix.blocks[i]? = some e.block) (r : BlockAt limits w e) (y : Mixed.Result) :
    readAt mode limits input i = .ok (some y) ↔ Mixed.File.Budget limits.observation ix e.batch.rows ∧
      LocalFits limits input e ∧ Mixed.File.Observed mode ix e.batch y := by
  have one := visit_iff (mode := mode) w (List.mem_of_getElem? pos) r 0 y
  rw [Nat.zero_add] at one
  rw [← one]
  cases h : visit mode limits input ix 0 e.block <;>
    simp [readAt, Mixed.File.index w, pos, Option.mapM, h, Except.mapError, bind, Except.bind]

public theorem indexed_accepted_iff (pos : ix.blocks[i]? = some e.block) (r : BlockAt limits w e) :
    (∃ y, readAt mode limits input i = .ok (some y)) ↔ Mixed.File.Budget limits.observation ix e.batch.rows ∧
      LocalFits limits input e ∧ e.batch.valid mode := by
  simp only [indexed_iff w pos r, exists_and_left, File.exists_batch]

private theorem blocks_iff (es : List Entry) (rs : ∀ e ∈ es, BlockAt limits w e)
    (sub : es.map Entry.block ⊆ ix.blocks) (i prior : Nat) (start : Mixed.File.Budget limits.observation ix prior)
    (ys : List Mixed.Result) :
    readBlocks mode limits input ix i prior (es.map Entry.block) = .ok ys ↔
      Mixed.File.Budget limits.observation ix (prior + totalRows es) ∧
      (∀ e ∈ es, LocalFits limits input e) ∧ List.Forall₂ (Mixed.File.Observed mode ix) (es.map Entry.batch) ys := by
  induction es generalizing i prior ys with
  | nil => cases ys <;> simp [readBlocks, totalRows, start]
  | cons e es ih =>
    have first := visit_iff (mode := mode) w (sub List.mem_cons_self) (rs e List.mem_cons_self) prior
    have rest := ih (fun x h => rs x (List.mem_cons_of_mem _ h))
      (fun _ h => sub (List.mem_cons_of_mem _ h)) (i + 1) (prior + e.batch.rows)
    have sum : totalRows (e :: es) = e.batch.rows + totalRows es := by simp [totalRows]
    rw [List.map_cons, readBlocks, bind_iff]
    simp only [mapped, first, bind_iff, pure, Except.pure, Except.ok.injEq,
      List.map_cons, sum, ← Nat.add_assoc, List.forall_mem_cons]
    constructor
    · rintro ⟨y, ⟨cap, fits, obs⟩, tail, read, rfl⟩
      rw [obs.2.1] at read
      obtain ⟨total, more, all⟩ := (rest cap tail).mp read
      exact ⟨total, ⟨fits, more⟩, .cons obs all⟩
    · rintro ⟨total, ⟨fits, more⟩, all⟩
      have le := Nat.le_add_right (prior + e.batch.rows) (totalRows es)
      have cap : Mixed.File.Budget limits.observation ix (prior + e.batch.rows) :=
        ⟨le.trans total.1, (Nat.mul_le_mul_left _ le).trans total.2⟩
      cases all with
      | cons obs tail =>
        refine ⟨_, ⟨cap, fits, obs⟩, _, ?_, rfl⟩
        rw [obs.2.1]
        exact (rest cap _).mpr ⟨total, more, tail⟩

variable {es : List Entry}

public theorem whole_iff (f : FileAt limits input ix es) (out : Mixed.File.Table) :
    read mode limits input = .ok out ↔ Mixed.File.Budget limits.observation ix (totalRows es) ∧
      (∀ e ∈ es, LocalFits limits input e) ∧ out.fields = ix.fields ∧
      List.Forall₂ (Mixed.File.Observed mode ix) (es.map Entry.batch) out.batches := by
  have all := blocks_iff (mode := mode) f.index es f.records (by simp [f.order]) 0 0 (by simp [Mixed.File.Budget])
  rw [f.order] at all
  rw [Mixed.Dispatch.read, Mixed.File.index f.index]
  change (readBlocks mode limits input ix 0 0 ix.blocks >>= fun ys => Except.ok (Mixed.File.Table.mk ix.fields ys)) =
    .ok out ↔ _
  rw [bind_iff]
  simp only [all, Nat.zero_add, Except.ok.injEq]
  constructor
  · rintro ⟨_, ⟨cap, fits, obs⟩, rfl⟩; exact ⟨cap, fits, rfl, obs⟩
  · rintro ⟨cap, fits, eq, obs⟩; exact ⟨out.batches, ⟨cap, fits, obs⟩, by rw [← eq]⟩

public theorem whole_accepted_iff (f : FileAt limits input ix es) :
    (∃ out, read mode limits input = .ok out) ↔ Mixed.File.Budget limits.observation ix (totalRows es) ∧
      (∀ e ∈ es, LocalFits limits input e) ∧ ∀ e ∈ es, e.batch.valid mode := by
  have slots := File.exists_batches (mode := mode) (ix := ix) (es.map Entry.batch)
  rw [List.forall_mem_map] at slots
  simp only [whole_iff f, ← slots]
  constructor
  · rintro ⟨out, cap, fits, _, obs⟩; exact ⟨cap, fits, out.batches, obs⟩
  · rintro ⟨cap, fits, ys, obs⟩; exact ⟨⟨ix.fields, ys⟩, cap, fits, rfl, obs⟩

private theorem visited {bs : List FileBlock} {ys : List Mixed.Result} {prior : Nat}
    (h : readBlocks mode limits input ix i prior bs = .ok ys) :
    List.Forall₂ (fun b y => visit mode limits input ix 0 b = .ok y) bs ys := by
  induction bs generalizing i prior ys with
  | nil => cases Except.ok.inj h; exact .nil
  | cons b bs ih =>
    rw [readBlocks, bind_iff] at h
    obtain ⟨y, one, h⟩ := h
    obtain ⟨tail, more, eq⟩ := (bind_iff ..).mp h
    cases Except.ok.inj eq
    exact .cons (fresh_visit ((mapped ..).mp one)) (ih more)

public theorem read_indexed {out : Mixed.File.Table} (h : read mode limits input = .ok out) :
    readAt mode limits input i = .ok out.batches[i]? := by
  obtain ⟨ix, idx, h⟩ := (bind_iff ..).mp h
  obtain ⟨ys, all, eq⟩ := (bind_iff ..).mp h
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

public theorem invalid_prefix (pos : ix.blocks[i]? = some b)
    (env : EnvelopeWire limits.observation.ipc input.toList b.offset (.metadata (b.metadataLength - 8)))
    (r : Mixed.Compressed.StoredAt limits (input.slice 16 w.schemaSize) (DateFile.metadataSlice input b) b.bodyLength)
    {d : Buffer} {word : Nat} (mem : d ∈ r.batch.buffers) (nonempty : d.length ≠ 0)
    (raw : (DateFile.bodySlice input b).readLE d.offset 8 = some word)
    (negative : 2^63 ≤ word) (bad : word ≠ 2^64 - 1) :
    (¬ ∃ y, readAt mode limits input i = .ok y) ∧ (¬ ∃ out, read mode limits input = .ok out) := by
  have inside := List.mem_of_getElem? pos
  have no := Mixed.Compressed.invalid_prefix (prior := 0) r mem nonempty raw negative bad
  rw [Mixed.Compressed.selected (Mixed.Compressed.codec r),
    ← compressed_eq w inside r.physicalLimit 0 r.codec] at no
  have fail : ¬ ∃ y, readAt mode limits input i = .ok y := by
    rintro ⟨y, h⟩
    simp only [readAt, Mixed.File.index w, pos, Option.mapM, visit, readBlock, compressed_probe w inside env r,
      Except.mapError, bind, Except.bind, with_compressed] at h
    cases hr : readCompressed limits input ix 0 b r.codec with
    | error _ => simp [hr] at h
    | ok result => exact no ⟨result, hr⟩
  exact ⟨fail, fun ⟨_, success⟩ => fail ⟨_, read_indexed success⟩⟩

end Silmaril.Proofs.Formats.Feather.V2.Decimal128.Mixed.Dispatch
