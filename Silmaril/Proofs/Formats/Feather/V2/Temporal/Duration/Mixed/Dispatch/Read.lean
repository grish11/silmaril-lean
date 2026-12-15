module

public import Silmaril.Formats.Feather.V2.Temporal.Duration.Mixed.Dispatch.Defs
import Silmaril.Formats.Feather.V2.Temporal.Duration.Mixed.File.Thms
import Silmaril.Formats.Feather.V2.Temporal.Duration.Mixed.Compressed.Thms
import Silmaril.Formats.Feather.V2.Temporal.Metadata.Thms
import Silmaril.Formats.Arrow.Metadata.Thms
import Silmaril.Formats.Arrow.FileReader.Thms
import Silmaril.Formats.Arrow.Framing.Thms
import Silmaril.Prelude.Bytes.Thms
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Duration.Mixed.File.Read

namespace Silmaril.Proofs.Formats.Feather.V2.Temporal.Duration.Mixed.Dispatch

open Silmaril.Formats.Arrow hiding Limits Error
open Silmaril.Formats.Feather.V2.Temporal Silmaril.Formats.Feather.V2.Temporal.Duration
open Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed.Dispatch (Limits probe compressedTag)
open Silmaril.Formats.Feather.V2.Temporal.Duration.Mixed.Dispatch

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
      LocalFits limits input e ∧ Mixed.File.Observed ix e.batch y := by
  rw [readBlock, codec w mem r]
  change readWith limits input ix prior e.block e.codec = .ok y ↔ _
  cases r with
  | plain r =>
    have cap := r.record.size
    rw [DateFile.bodySlice, KBytes.len_slice] at cap
    simp only [readWith, mapped, LocalFits, MixedDay.Dispatch.Codec.Fits, cap, true_and]
    exact Mixed.File.block_iff w mem r prior y
  | compressed env r =>
    have cap := r.physicalLimit
    rw [DateFile.bodySlice, KBytes.len_slice] at cap
    have schema := Except.ok.inj ((Mixed.read_schema r.header).symm.trans
      (Mixed.read_schema w.message))
    simp only [with_compressed, mapped, LocalFits, compressed_fits]
    rw [compressed_eq w mem cap, ← Mixed.Compressed.selected (Mixed.Compressed.codec r.toStoredAt),
      Mixed.Compressed.read_iff r, Mixed.Compressed.Fits, schema]
    simp only [Mixed.File.Budget, Mixed.File.Observed]
    tauto

variable {i : Nat}

include w in
public theorem absent_iff :
    readAt limits input i = .ok none ↔ ix.blocks[i]? = none := by
  simp only [readAt, Mixed.File.index w, Except.mapError, bind, Except.bind]
  cases ix.blocks[i]? with
  | none => simp [Option.mapM, pure, Except.pure]
  | some b => cases h : readBlock limits input ix 0 b <;> simp [Option.mapM, h]

public theorem indexed_iff (pos : ix.blocks[i]? = some e.block) (r : BlockAt limits w e) (y : Mixed.Result) :
    readAt limits input i = .ok (some y) ↔ Mixed.File.Budget limits.observation ix e.batch.rows ∧
      LocalFits limits input e ∧ Mixed.File.Observed ix e.batch y := by
  have one := block_iff w (List.mem_of_getElem? pos) r 0 y
  rw [Nat.zero_add] at one
  rw [← one]
  cases h : readBlock limits input ix 0 e.block <;>
    simp [readAt, Mixed.File.index w, pos, Option.mapM, h, Except.mapError, bind, Except.bind]

public theorem indexed_accepted_iff (pos : ix.blocks[i]? = some e.block) (r : BlockAt limits w e) :
    (∃ y, readAt limits input i = .ok (some y)) ↔ Mixed.File.Budget limits.observation ix e.batch.rows ∧
      LocalFits limits input e ∧ e.batch.valid := by
  simp only [indexed_iff w pos r, exists_and_left, File.exists_batch]

private theorem blocks_iff (es : List Entry) (rs : ∀ e ∈ es, BlockAt limits w e)
    (sub : es.map Entry.block ⊆ ix.blocks) (i prior : Nat) (start : Mixed.File.Budget limits.observation ix prior)
    (ys : List Mixed.Result) :
    readBlocks limits input ix i prior (es.map Entry.block) = .ok ys ↔
      Mixed.File.Budget limits.observation ix (prior + totalRows es) ∧
      (∀ e ∈ es, LocalFits limits input e) ∧ List.Forall₂ (Mixed.File.Observed ix) (es.map Entry.batch) ys := by
  induction es generalizing i prior ys with
  | nil => cases ys <;> simp [readBlocks, totalRows, start]
  | cons e es ih =>
    have first := block_iff w (sub List.mem_cons_self) (rs e List.mem_cons_self) prior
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
    read limits input = .ok out ↔ Mixed.File.Budget limits.observation ix (totalRows es) ∧
      (∀ e ∈ es, LocalFits limits input e) ∧ out.fields = ix.fields ∧
      List.Forall₂ (Mixed.File.Observed ix) (es.map Entry.batch) out.batches := by
  have all := blocks_iff f.index es f.records (by simp [f.order]) 0 0 (by simp [Mixed.File.Budget])
  rw [f.order] at all
  rw [Mixed.Dispatch.read, Mixed.File.index f.index]
  change (readBlocks limits input ix 0 0 ix.blocks >>= fun ys => Except.ok (Mixed.File.Table.mk ix.fields ys)) =
    .ok out ↔ _
  rw [bind_iff]
  simp only [all, Nat.zero_add, Except.ok.injEq]
  constructor
  · rintro ⟨_, ⟨cap, fits, obs⟩, rfl⟩; exact ⟨cap, fits, rfl, obs⟩
  · rintro ⟨cap, fits, eq, obs⟩; exact ⟨out.batches, ⟨cap, fits, obs⟩, by rw [← eq]⟩

public theorem whole_accepted_iff (f : FileAt limits input ix es) :
    (∃ out, read limits input = .ok out) ↔ Mixed.File.Budget limits.observation ix (totalRows es) ∧
      (∀ e ∈ es, LocalFits limits input e) ∧ ∀ e ∈ es, e.batch.valid := by
  have slots := File.exists_batches (ix := ix) (es.map Entry.batch)
  rw [List.forall_mem_map] at slots
  simp only [whole_iff f, ← slots]
  constructor
  · rintro ⟨out, cap, fits, _, obs⟩; exact ⟨cap, fits, out.batches, obs⟩
  · rintro ⟨cap, fits, ys, obs⟩; exact ⟨⟨ix.fields, ys⟩, cap, fits, rfl, obs⟩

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

private theorem visited {bs : List FileBlock} {ys : List Mixed.Result} {prior : Nat}
    (h : readBlocks limits input ix i prior bs = .ok ys) :
    List.Forall₂ (fun b y => readBlock limits input ix 0 b = .ok y) bs ys := by
  induction bs generalizing i prior ys with
  | nil => cases Except.ok.inj h; exact .nil
  | cons b bs ih =>
    rw [readBlocks, bind_iff] at h
    obtain ⟨y, one, h⟩ := h
    obtain ⟨tail, more, eq⟩ := (bind_iff ..).mp h
    cases Except.ok.inj eq
    exact .cons (fresh ((mapped ..).mp one)) (ih more)

public theorem read_indexed {out : Mixed.File.Table} (h : read limits input = .ok out) :
    readAt limits input i = .ok out.batches[i]? := by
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
    (¬ ∃ y, readAt limits input i = .ok y) ∧ (¬ ∃ out, read limits input = .ok out) := by
  have inside := List.mem_of_getElem? pos
  have no := Mixed.Compressed.invalid_prefix (prior := 0) r mem nonempty raw negative bad
  rw [Mixed.Compressed.selected (Mixed.Compressed.codec r),
    ← compressed_eq w inside r.physicalLimit 0 r.codec] at no
  have fail : ¬ ∃ y, readAt limits input i = .ok y := by
    rintro ⟨y, h⟩
    simp only [readAt, Mixed.File.index w, pos, Option.mapM, readBlock, compressed_probe w inside env r,
      Except.mapError, bind, Except.bind, with_compressed] at h
    cases hr : readCompressed limits input ix 0 b r.codec with
    | error _ => simp [hr] at h
    | ok result => exact no ⟨result, hr⟩
  exact ⟨fail, fun ⟨_, success⟩ => fail ⟨_, read_indexed success⟩⟩

end Silmaril.Proofs.Formats.Feather.V2.Temporal.Duration.Mixed.Dispatch
