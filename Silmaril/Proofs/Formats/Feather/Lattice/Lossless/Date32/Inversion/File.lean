module

public import Silmaril.Formats.Feather.Lattice.Lossless.Date32.Defs
import Silmaril.Formats.Feather.Lattice.Lossless.Date32.Thms
import Silmaril.Formats.Feather.V2.Temporal.Inversion.Day.Thms
import all Silmaril.Formats.Arrow.DateFile.Defs
import Silmaril.Formats.Arrow.DateFile.Thms
import Silmaril.Formats.Arrow.DateBatch.Thms
import Silmaril.Formats.Arrow.FileReader.Thms
import Silmaril.Formats.Arrow.Framing.Thms
import Silmaril.Formats.DateInterop.Thms

namespace Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Date32.Inversion

open Silmaril.Formats Silmaril.Formats.Arrow Silmaril.Formats.Feather
open Silmaril.Formats.Feather.Lattice.Lossless.Date32

variable {input : KBytes} {ipc : Limits} {idx : DateFile.Index input} {name : String}

private theorem span_checked (h : DateFile.readIndex ipc input = .ok idx) :
    FileReader.readFooterSpan ipc input = .ok idx.span := by
  unfold DateFile.readIndex at h
  cases e : FileReader.readFooterSpan ipc input <;>
    simp only [e, Except.mapError, bind, Except.bind] at h
  · contradiction
  repeat' first | contradiction | split at h
  cases Except.ok.inj h
  rfl

private def daysOf (dates : DateValues.Column) : Days :=
  dates.map (fun d => d.bind DateInterop.Date32.ofCivil?)

-- A civil date need not be in the signed DATE32 range in general.
-- Each present result of this reader comes from an actual 32-bit word.
private theorem representable {v : DateValues.View} {is : List Nat} {xs : DateValues.Column}
    (wire : List.Forall₂ (DateValues.SlotWire .day v) is xs) : civil (daysOf xs) = xs := by
  induction wire with
  | nil => rfl
  | cons slot _ ih =>
    obtain ⟨valid, word, _, _, value⟩ := slot
    cases valid
    · cases value
      exact congrArg (List.cons none) ih
    · obtain ⟨_, code, rfl⟩ := value
      cases Option.some.inj code
      simpa [civil, daysOf] using
        congrArg (List.cons (some (DateInterop.Date32.toCivil (Int32.ofNat word)))) ih

private theorem indexed_days (h : DateFile.readIndex ipc input = .ok idx) (f : idx.field = field name)
    {i : Nat} {xs : DateValues.Column} (read : idx.readAt ipc i = .ok (some xs)) :
    civil (daysOf xs) = xs := by
  obtain ⟨_, _, _, _, _, _, decoded⟩ := DateFile.Index.readAt_exact h read
  obtain ⟨_, _, _, unit, _, _, parsed, _, _, _, _, wire⟩ := (DateBatch.decode_iff ..).mp decoded
  have schema := (DateFile.readIndex_exact h).2.2.1
  rw [parsed] at schema
  have day : unit = .day := by
    simp [DateFile.Index.schema, f, field] at schema
    exact schema.2.2.2
  subst unit
  exact representable wire.1

-- Observing absence at the end as well as all present records fixes the
-- number of batches, even when the file contains empty records.
private theorem coverage {dates : List DateValues.Column}
    (all : ∀ i, idx.readAt ipc i = .ok dates[i]?) : idx.blocks.length = dates.length := by
  have ends (i : Nat) : dates.length ≤ i ↔ idx.blocks.length ≤ i := by
    have absent := idx.readAt_absent_iff (limits := ipc) i
    rw [all i] at absent
    simpa using absent
  exact Nat.le_antisymm ((ends _).mp le_rfl) ((ends _).mpr le_rfl)

private theorem records {batches : List Days} (f : idx.field = field name)
    (all : ∀ i, idx.readAt ipc i = .ok (batches.map civil)[i]?) :
    List.Forall₂ (fun b xs => Nonempty (RecordAt ipc input b xs)) idx.blocks batches := by
  refine List.forall₂_iff_get.mpr ⟨by simpa using coverage all, fun i hi hd => ?_⟩
  obtain ⟨_, offset, size, aligned, padded, inside⟩ :=
    idx.fits.block_range (List.get_mem idx.blocks ⟨i, hi⟩)
  have extent := idx.span.extent
  apply (record_iff name idx.span.source size (by omega) padded (by omega)).mp
  have read := all i
  rw [DateFile.Index.readAt, List.getElem?_eq_getElem hi, List.getElem?_map,
    List.getElem?_eq_getElem hd, f] at read
  cases eq : DateFile.readRecord ipc input (field name) idx.blocks[i] <;>
    simp [Option.mapM, eq, Except.mapError] at read
  simpa using read

private theorem flatten_length (batches : List Days) :
    (batches.map civil).flatten.length = batches.flatten.length := by
  simp [List.length_flatten, List.map_map, Function.comp_def, civil]

variable {limits : ObservationLimits}

public theorem indexed_iff {dates : List DateValues.Column} :
    (∃ idx, DateFile.readIndex limits.ipc input = .ok idx ∧ idx.field = field name ∧
      ∀ i, idx.readAt limits.ipc i = .ok dates[i]?) ∧
      dates.flatten.length ≤ limits.totalRows ∧ dates.flatten.length ≤ limits.totalCells ↔
    ∃ batches, dates = batches.map civil ∧ Nonempty (FileAt limits input name batches) := by
  constructor
  · rintro ⟨⟨idx, read, f, all⟩, rows, cells⟩
    let batches := dates.map daysOf
    have exactDays : dates = batches.map civil := by
      refine List.ext_getElem (by simp [batches]) ?_
      intro i hi hj
      have atIndex := all i
      rw [List.getElem?_eq_getElem hi] at atIndex
      simpa [batches] using (indexed_days read f atIndex).symm
    rw [exactDays] at all rows cells
    rw [flatten_length] at rows cells
    obtain ⟨leading, padding, trailing, length, signed, _⟩ :=
      FileReader.readFooterSpan_verified (span_checked read)
    obtain ⟨footer, env, sch, eos⟩ := DateFile.readIndex_exact read
    have schema : idx.schema = V2.Temporal.Metadata.Day.schema name := by
      simp [DateFile.Index.schema, f, field, V2.Temporal.Metadata.Day.schema]
    rw [schema] at footer sch
    obtain ⟨index⟩ := V2.Temporal.Inversion.Day.footer_iff.mp footer
    let w : FileAt limits input name batches := {
      span := idx.span, leading := leading, padding := padding, trailing := trailing,
      lengthWord := length, signedLength := signed, blocks := idx.blocks, footer := index,
      schemaSize := idx.schemaSize, schemaPrefix := (readEnvelope_iff _ _ _ _ idx.span.source).mp env,
      schema := V2.Temporal.Inversion.Day.schema_iff.mp sch, fits := idx.fits,
      eos := (readEnvelope_iff _ _ _ _ idx.span.source).mp eos,
      records := records f all, rowLimit := rows, cellLimit := cells }
    exact ⟨batches, exactDays, ⟨w⟩⟩
  · rintro ⟨batches, rfl, ⟨w⟩⟩
    obtain ⟨idx, read, _, _, f, _, _, all⟩ := reads w
    rw [flatten_length]
    exact ⟨⟨idx, read, f, all⟩, w.rowLimit, w.cellLimit⟩

public theorem file_iff {batches : List Days} :
    (∃ idx, DateFile.readIndex limits.ipc input = .ok idx ∧ idx.field = field name ∧
      ∀ i, idx.readAt limits.ipc i = .ok (batches.map civil)[i]?) ∧
      batches.flatten.length ≤ limits.totalRows ∧ batches.flatten.length ≤ limits.totalCells ↔
    Nonempty (FileAt limits input name batches) := by
  rw [← flatten_length batches, indexed_iff]
  refine ⟨fun ⟨other, eq, witness⟩ => ?_, fun w => ⟨batches, rfl, w⟩⟩
  have left : daysOf ∘ civil = id := funext recover
  have same : batches = other := by
    simpa only [List.map_map, left, List.map_id] using congrArg (List.map daysOf) eq
  exact same.symm ▸ witness

end Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Date32.Inversion
