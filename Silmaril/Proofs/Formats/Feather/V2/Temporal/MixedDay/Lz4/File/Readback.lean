module

public import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Lz4.File.Defs
import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Lz4.Thms
import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Reader.Thms
import Silmaril.Formats.Feather.V2.Temporal.Metadata.MixedDay.Thms
import Silmaril.Formats.Arrow.FileReader.Thms
import Silmaril.Formats.Arrow.Framing.Thms
import Silmaril.Prelude.Bytes.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.Temporal.MixedDay.Lz4.File

open Silmaril.Formats.Arrow Silmaril.Formats.Feather.V2.Temporal
open Silmaril.Formats.Feather.V2.Temporal.MixedDay.Lz4.File
open MixedFlat.Timestamp (Batch)

variable {limits : ObservationLimits} {codec : BodyCompression.Lz4Frame.Limits}
  {input : KBytes} {ix : Index}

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
  have fields := (MixedDay.Reader.bindings (i := 0)).mpr w.binding
  have little : ix.schema.endianness = .little := w.footer.schema.little
  have width : ix.schema.fields.length ≤ ipc.fields := w.footer.schema.budget
  have count : ix.blocks.length ≤ ipc.batches := w.footer.budget
  simp [readIndex, span, Metadata.MixedDay.read_footer w.footer, env, Nat.not_lt.mpr count,
    w.fits, marker, Metadata.MixedDay.read_schema w.message, little, Nat.not_lt.mpr width,
    fields, Except.mapError, bind, Except.bind, pure, Except.pure]

-- Only the row and cell bounds depend on the earlier batches.
private theorem block {b : FileBlock} {t : Batch} {prior : Nat}
    (w : IndexAt limits.ipc input ix) (mem : b ∈ ix.blocks)
    (r : BlockAt limits codec input ix.schema b t)
    (compact : BodyCompression.Internal.compactSource 32 (body input b) = true)
    (rows : prior + t.rowCount ≤ limits.totalRows)
    (cells : ix.fields.length * (prior + t.rowCount) ≤ limits.totalCells) :
    readBlock limits codec input ix.schema prior b = .ok t := by
  obtain ⟨_, align, minSize, padded, bodyAlign, inside⟩ := w.fits.block_range mem
  have env := (readEnvelope_iff _ _ _ _ w.span.source).mpr r.envelope
  have size : 8 + (b.metadataLength - 8) = b.metadataLength := by omega
  have extent := w.span.extent
  have bound := r.record.physicalLimit
  rw [body, KBytes.len_slice] at bound
  have raw := (readBody_iff limits.ipc input (b.offset + b.metadataLength) b.bodyLength (body input b)).mpr
    ⟨by omega, bodyAlign, bound, inside.trans (by omega), rfl⟩
  have width := r.record.binding.length_eq.symm.trans w.binding.length_eq
  let shifted : MixedDay.Lz4.RecordAt limits codec ix.schema prior _ _ t :=
    { r.record with rowLimit := by rwa [← r.record.rows],
                    cellLimit := by rwa [width, ← r.record.rows] }
  have decoded := MixedDay.Lz4.complete shifted compact
  simp [readBlock, env, size, raw, decoded, Except.mapError, bind, Except.bind]

public theorem indexed {i : Nat} {b : FileBlock} {t : Batch}
    (w : IndexAt limits.ipc input ix) (pos : ix.blocks[i]? = some b)
    (r : BlockAt limits codec input ix.schema b t)
    (compact : BodyCompression.Internal.compactSource 32 (body input b) = true) :
    readAt limits codec input i = .ok ⟨ix.schema, ⟨ix.fields, [t]⟩⟩ := by
  have width := w.binding.length_eq.symm.trans r.record.binding.length_eq
  have one := block (prior := 0) w (List.mem_of_getElem? pos) r compact
    (by rw [r.record.rows]; exact r.record.rowLimit)
    (by rw [width, r.record.rows]; exact r.record.cellLimit)
  simp [readAt, index w, pos, one, Except.mapError, bind, Except.bind, pure, Except.pure]

private theorem blocks (w : IndexAt limits.ipc input ix) (compact : Compact input ix.blocks)
    {bs : List FileBlock} {ts : List Batch}
    (rs : List.Forall₂ (fun b t => Nonempty (BlockAt limits codec input ix.schema b t)) bs ts)
    (sub : bs ⊆ ix.blocks) (i prior : Nat)
    (rows : prior + (ts.map Batch.rowCount).sum ≤ limits.totalRows)
    (cells : ix.fields.length * (prior + (ts.map Batch.rowCount).sum) ≤ limits.totalCells) :
    readBlocks limits codec input ix.schema i prior bs = .ok ts := by
  induction rs generalizing i prior with
  | nil => rfl
  | @cons b t bs ts r more ih =>
    obtain ⟨r⟩ := r
    have mem := sub List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, ← Nat.add_assoc] at rows cells
    have le := Nat.le_add_right (prior + t.rowCount) (ts.map Batch.rowCount).sum
    have one := block w mem r (compact b mem) (le.trans rows) ((Nat.mul_le_mul_left _ le).trans cells)
    have rest := ih (fun _ h => sub (List.mem_cons_of_mem _ h)) (i + 1) (prior + t.rowCount) rows cells
    simp [readBlocks, one, rest, Except.mapError, bind, Except.bind, pure, Except.pure]

public theorem complete {schema : SchemaReader.Schema} {storage : MixedFlat.Timestamp.Stream}
    (w : FileAt limits codec input schema storage) (compact : Compact input w.blocks) :
    MixedDay.Lz4.File.read limits codec input = .ok ⟨schema, storage⟩ := by
  have all := blocks w.index compact w.records (by intro _ h; exact h) 0 0
    (by simpa using w.rowLimit) (by simpa using w.cellLimit)
  simp [MixedDay.Lz4.File.read, index w.index, all, bind, Except.bind, pure, Except.pure]

public theorem batch {schema : SchemaReader.Schema} {storage : MixedFlat.Timestamp.Stream}
    (w : FileAt limits codec input schema storage) (compact : Compact input w.blocks)
    (j : Nat) (hj : j < storage.batches.length) :
    let b := w.blocks[j]'(w.records.length_eq.symm ▸ hj)
    let t := storage.batches[j]
    readAt limits codec input j = .ok ⟨schema, ⟨storage.fields, [t]⟩⟩ ∧
      ∃ r : BlockAt limits codec input schema b t, r.record.fields = storage.fields ∧
        ∀ i name, schema.fields[i]? = some ⟨name, true, .date .day⟩ →
          MixedDay.DayRead limits.ipc (MixedDay.Lz4.packed (body input b) r.record.expanded).2
            r.record.assignment.groups t.columns i := by
  have hi := w.records.length_eq.symm ▸ hj
  obtain ⟨r⟩ := w.records.get hi hj
  have small := compact _ (List.get_mem w.blocks ⟨j, hi⟩)
  have fields := (MixedDay.Reader.bindings (i := 0)).mpr w.index.binding
  have same := (MixedDay.Reader.bindings (i := 0)).mpr r.record.binding
  exact ⟨indexed w.index (List.getElem?_eq_getElem hi) r small, r, Except.ok.inj (same.symm.trans fields),
    fun _ _ pos => MixedDay.Lz4.day_at r.record small pos⟩

end Silmaril.Proofs.Formats.Feather.V2.Temporal.MixedDay.Lz4.File
