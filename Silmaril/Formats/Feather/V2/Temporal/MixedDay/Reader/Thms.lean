module

public import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Reader.Defs
public import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Defs
import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Thms
import Silmaril.Proofs.Formats.Feather.V2.Temporal.MixedDay.Reader.File

/-! Exact acceptance of the independent bounded uncompressed mixed DAY
profile. Logical annotations and the complete ordered batch list are
observed separately. The native DAY law uses the original mixed body. -/

public section

namespace Silmaril.Formats.Feather.V2.Temporal.MixedDay.Reader

open Arrow

/-- The positional binding admits exactly the supported storage layouts. -/
theorem bindings {fs : List SchemaReader.Field} {gs : List MixedFlat.Timestamp.Field} {i : Nat} :
    (fs.zipIdx i).mapM (fun (f, j) => bindField f j) = .ok gs ↔ List.Forall₂ Storage fs gs :=
  Proofs.Formats.Feather.V2.Temporal.MixedDay.Reader.bindings

theorem bindField_iff {f : SchemaReader.Field} {g : MixedFlat.Timestamp.Field} {i : Nat} :
    bindField f i = .ok g ↔ Storage f g :=
  Proofs.Formats.Feather.V2.Temporal.MixedDay.Reader.bindField_iff

variable {limits : ObservationLimits} {input : KBytes} {result : Result}

/-- The byte witness alone suffices, including for empty batch lists. -/
theorem complete {schema : SchemaReader.Schema} {storage : MixedFlat.Timestamp.Stream}
    (w : FileAt limits input schema storage) : read limits input = .ok ⟨schema, storage⟩ :=
  Proofs.Formats.Feather.V2.Temporal.MixedDay.Reader.complete w

/-- Recover both independent metadata locations and every indexed record. -/
theorem sound (h : read limits input = .ok result) :
    Nonempty (FileAt limits input result.schema result.storage) :=
  Proofs.Formats.Feather.V2.Temporal.MixedDay.Reader.sound h

theorem read_iff :
    read limits input = .ok result ↔ Nonempty (FileAt limits input result.schema result.storage) :=
  ⟨sound, fun ⟨w⟩ => complete w⟩

/-- Each returned batch has the declared shape. At every DAY position
its signed slots agree with native DATE decoding on the original buffers. -/
theorem batches (h : read limits input = .ok result) :
    ∃ w : FileAt limits input result.schema result.storage,
      ∀ j (hj : j < result.storage.batches.length),
        let b := w.blocks[j]'(w.records.length_eq.symm ▸ hj)
        let t := result.storage.batches[j]
        List.Forall₂ (ColumnShape t.rowCount) result.storage.fields t.columns ∧
          ∃ r : Metadata.RecordAt limits.ipc input result.storage.fields b t,
            ∀ i name, result.schema.fields[i]? = some ⟨name, true, .date .day⟩ →
              DayRead limits.ipc (input.slice (b.offset + b.metadataLength) b.bodyLength)
                r.assignment.groups t.columns i := by
  obtain ⟨w⟩ := sound h
  exact ⟨w, batch w⟩

end Silmaril.Formats.Feather.V2.Temporal.MixedDay.Reader
