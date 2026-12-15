module

public import Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed.File.Defs
import Silmaril.Formats.Feather.V2.Temporal.Metadata.Date64.Mixed.Footer.Thms
import Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed.Thms
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Date64.Mixed.Record
import Silmaril.Formats.Arrow.FileReader.Thms
import Silmaril.Formats.Arrow.Framing.Thms
import Silmaril.Prelude.Bytes.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.Temporal.Date64.Mixed.File

open Silmaril.Formats.Arrow Silmaril.Formats.Feather.V2.Temporal
open Silmaril.Formats.Feather.V2.Temporal.Date64
open Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed.File

variable {limits : ObservationLimits} {input : KBytes} {ix : Index}

public theorem index {ipc : Limits} (w : IndexAt ipc input ix) : readIndex ipc input = .ok ix := by
  have before : 8 ≤ w.span.start := by
    have fits := w.fits
    cases eq : ix.blocks with
    | nil => rw [eq, FileReader.BlocksFit] at fits; omega
    | cons b bs =>
      rw [eq] at fits
      obtain ⟨addr, _, _, _, _, inside, _⟩ := fits
      unfold FileBlock.endOffset at inside
      omega
  have extent := w.span.extent
  have start : input.len - 10 - w.span.length = w.span.start := by omega
  have span : FileReader.readFooterSpan ipc input = .ok w.span := by
    have positive := w.span.positive
    have cap := w.footer.header.budget
    rw [KBytes.len_slice] at cap
    simp (disch := omega) [FileReader.readFooterSpan, w.span.source, w.leading, w.padding, w.trailing,
      w.lengthWord, Nat.not_le.mpr w.signedLength, Nat.not_lt.mpr cap,
      start, w.span.aligned, ite_eq_right, dite_eq_right]
  have env := (readEnvelope_iff _ _ _ _ w.span.source).mpr w.schemaPrefix
  have marker := (readEnvelope_iff _ _ _ _ w.span.source).mpr w.marker
  have fields := bindings w.binding 0
  have little : ix.schema.endianness = .little := w.footer.schema.little
  have width : ix.schema.fields.length ≤ ipc.fields := w.footer.schema.budget
  have count : ix.blocks.length ≤ ipc.batches := w.footer.budget
  simp [readIndex, span, Metadata.Date64.Mixed.read_footer w.footer, env, Nat.not_lt.mpr count,
    w.fits, marker, Metadata.Date64.Mixed.read_schema w.message, little, Nat.not_lt.mpr width,
    fields, Except.mapError, bind, Except.bind, pure, Except.pure]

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
    Metadata.Date64.Mixed.read_schema w.message, w.footer.schema.little, bindings w.binding,
    ne_eq, not_true_eq_false, ↓reduceIte, Except.mapError, bind, Except.bind, pure, Except.pure]
  rfl

private theorem block_iff (w : IndexAt limits.ipc input ix) (mem : b ∈ ix.blocks)
    (r : BlockAt w b x) (prior : Nat) (y : Mixed.Result) :
    readBlock limits input ix prior b = .ok y ↔ Budget limits ix (prior + x.rows) ∧ Observed ix x y := by
  have cap := r.record.size
  rw [DateFile.bodySlice, KBytes.len_slice] at cap
  have schema := Except.ok.inj ((Metadata.Date64.Mixed.read_schema r.record.header).symm.trans
    (Metadata.Date64.Mixed.read_schema w.message))
  have width := r.record.binding.length_eq.symm
  rw [schema, w.binding.length_eq] at width
  rw [block_eq w mem r.envelope cap, Mixed.read_iff r.record, width, schema, r.rows, r.slots]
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
    (∃ y, Observed ix x y) ↔ Mixed.Aligned x.values := by
  rw [← exists_columns]
  constructor
  · rintro ⟨y, _, _, h⟩; exact ⟨y.columns, h⟩
  · rintro ⟨cs, h⟩; exact ⟨⟨ix.schema, x.rows, cs⟩, rfl, rfl, h⟩

public theorem indexed_accepted_iff (w : IndexAt limits.ipc input ix) (pos : ix.blocks[i]? = some b)
    (r : BlockAt w b x) :
    (∃ y, readAt limits input i = .ok (some y)) ↔ Budget limits ix x.rows ∧ Mixed.Aligned x.values := by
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
    rw [readBlocks, bind_iff]
    simp only [mapped, first, bind_iff, pure, Except.pure, Except.ok.injEq,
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
      out.schema = ix.schema ∧ List.Forall₂ (Observed ix) xs out.batches := by
  have all := blocks_iff w rs (fun _ h => h) 0 0 (by simp [Budget])
  rw [Mixed.File.read, index w]
  change (readBlocks limits input ix 0 0 ix.blocks >>= fun ys => Except.ok (Table.mk ix.schema ys)) =
    .ok out ↔ _
  rw [bind_iff]
  simp only [all, Nat.zero_add, Except.ok.injEq]
  constructor
  · rintro ⟨_, ⟨cap, obs⟩, rfl⟩; exact ⟨cap, rfl, obs⟩
  · rintro ⟨cap, eq, obs⟩; exact ⟨out.batches, ⟨cap, obs⟩, by rw [← eq]⟩

private theorem exists_batches (xs : List Batch) :
    (∃ ys, List.Forall₂ (Observed ix) xs ys) ↔ ∀ x ∈ xs, Mixed.Aligned x.values := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.forall_mem_cons, ← exists_batch (ix := ix), ← ih]
    constructor
    · rintro ⟨_, h⟩; cases h with | cons a b => exact ⟨⟨_, a⟩, ⟨_, b⟩⟩
    · rintro ⟨⟨_, a⟩, ⟨_, b⟩⟩; exact ⟨_, .cons a b⟩

public theorem whole_accepted_iff (w : IndexAt limits.ipc input ix) (rs : Records w xs) :
    (∃ out, read limits input = .ok out) ↔
      Budget limits ix (xs.map Batch.rows).sum ∧ ∀ x ∈ xs, Mixed.Aligned x.values := by
  simp only [whole_iff w rs, ← exists_batches (ix := ix)]
  constructor
  · rintro ⟨out, cap, _, obs⟩; exact ⟨cap, out.batches, obs⟩
  · rintro ⟨cap, ys, obs⟩; exact ⟨⟨ix.schema, ys⟩, cap, rfl, obs⟩

end Silmaril.Proofs.Formats.Feather.V2.Temporal.Date64.Mixed.File
