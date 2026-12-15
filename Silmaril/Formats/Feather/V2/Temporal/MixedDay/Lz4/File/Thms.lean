module

public import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Lz4.File.Defs
import Silmaril.Proofs.Formats.Feather.V2.Temporal.MixedDay.Lz4.File.Readback

/-! Independent framing, metadata and payloads imply successful indexed
and whole-file reads. There is no assumption of successful decoding.
The converse is in Temporal.Inversion.Lz4.File.Thms. -/

public section

namespace Silmaril.Formats.Feather.V2.Temporal.MixedDay.Lz4.File

open Arrow
open MixedFlat.Timestamp (Batch)

variable {limits : ObservationLimits} {codec : BodyCompression.Lz4Frame.Limits}
  {input : KBytes} {ix : Index}

/-- Recover the checked index without assuming either schema parse. -/
theorem index {ipc : Limits} (w : IndexAt ipc input ix) : readIndex ipc input = .ok ix :=
  Proofs.Formats.Feather.V2.Temporal.MixedDay.Lz4.File.index w

/-- Read just the selected record. This needs no witness for any other body. -/
theorem indexed {i : Nat} {b : FileBlock} {t : Batch}
    (w : IndexAt limits.ipc input ix) (pos : ix.blocks[i]? = some b)
    (r : BlockAt limits codec input ix.schema b t)
    (compact : BodyCompression.Internal.compactSource 32 (body input b) = true) :
    readAt limits codec input i = .ok ⟨ix.schema, ⟨ix.fields, [t]⟩⟩ :=
  Proofs.Formats.Feather.V2.Temporal.MixedDay.Lz4.File.indexed w pos r compact

/-- Read every record, preserving the full logical schema and original batch cuts. -/
theorem complete {schema : SchemaReader.Schema} {storage : MixedFlat.Timestamp.Stream}
    (w : FileAt limits codec input schema storage) (compact : Compact input w.blocks) :
    read limits codec input = .ok ⟨schema, storage⟩ :=
  Proofs.Formats.Feather.V2.Temporal.MixedDay.Lz4.File.complete w compact

/-- Each indexed result agrees with the corresponding whole-file batch.
DAY decoding on its expanded buffers retains the signed days and nulls. -/
theorem batch {schema : SchemaReader.Schema} {storage : MixedFlat.Timestamp.Stream}
    (w : FileAt limits codec input schema storage) (compact : Compact input w.blocks)
    (j : Nat) (hj : j < storage.batches.length) :
    let b := w.blocks[j]'(w.records.length_eq.symm ▸ hj)
    let t := storage.batches[j]
    readAt limits codec input j = .ok ⟨schema, ⟨storage.fields, [t]⟩⟩ ∧
      ∃ r : BlockAt limits codec input schema b t, r.record.fields = storage.fields ∧
        ∀ i name, schema.fields[i]? = some ⟨name, true, .date .day⟩ →
          MixedDay.DayRead limits.ipc (MixedDay.Lz4.packed (body input b) r.record.expanded).2
            r.record.assignment.groups t.columns i :=
  Proofs.Formats.Feather.V2.Temporal.MixedDay.Lz4.File.batch w compact j hj

/-- An empty index cannot return a synthetic empty record. -/
theorem out_of_range (w : IndexAt limits.ipc input ix) {j : Nat} (h : ix.blocks.length ≤ j) :
    readAt limits codec input j = .error (.noBatch j) := by
  simp [readAt, index w, List.getElem?_eq_none h, bind, Except.bind]
  rfl

end Silmaril.Formats.Feather.V2.Temporal.MixedDay.Lz4.File
