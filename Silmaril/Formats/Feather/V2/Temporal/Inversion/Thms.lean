module

public import Silmaril.Formats.Feather.V2.Temporal.Metadata.Defs
public import Silmaril.Formats.Feather.V2.Temporal.Reader.Defs
import Silmaril.Formats.Feather.V2.Temporal.Metadata.Thms
import Silmaril.Formats.Feather.V2.Temporal.Reader.Thms
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Inversion.Record
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Inversion.File

/-! Exact acceptance of the independently specified mixed temporal profile.
The standalone normalized schema parser also admits big endianness and
dates. The existing whole-file binder excludes both. No additional byte
condition or parser-success premise is needed in the file equivalence. -/

public section

namespace Silmaril.Formats.Feather.V2.Temporal.Inversion

open Arrow Metadata

/-- Recover the V5 header, ordered signed word pairs, optional slots and
bounds of an uncompressed RecordBatch. -/
theorem record_iff {limits : Limits} {s : KBytes} {rec : RecordBatch} {len : Nat} :
    readMessage limits s = .ok ⟨.recordBatch rec, len⟩ ↔ Nonempty (BatchAt limits s rec len) :=
  ⟨Proofs.Formats.Feather.V2.Temporal.Inversion.record, fun ⟨w⟩ => Metadata.read_record w⟩

/-- Exact restrictions relative to standalone normalized Schema parsing.
Zone strings remain unrestricted here, including present empty strings. -/
theorem schema_iff {limits : Limits} {s : KBytes} {sch : SchemaReader.Schema} :
    SchemaMessage limits s sch ↔ SchemaReader.readMessage limits s = .ok sch ∧
      sch.endianness = .little ∧ ∀ f ∈ sch.fields, ∀ d, f.type ≠ .date d :=
  Proofs.Formats.Feather.V2.Temporal.Inversion.schema_iff

/-- The same restrictions suffice for the duplicate schema and block list. -/
theorem footer_iff {limits : Limits} {s : KBytes} {f : SchemaReader.FileFooter} :
    Nonempty (FooterAt limits s f) ↔ SchemaReader.readFileFooter limits s = .ok f ∧
      f.schema.endianness = .little ∧ ∀ field ∈ f.schema.fields, ∀ d, field.type ≠ .date d :=
  Proofs.Formats.Feather.V2.Temporal.Inversion.footer_iff

/-- Upgrade the existing relation on the identical slices and block index. -/
theorem file {limits : ObservationLimits} {input : KBytes} {t : MixedFlat.Timestamp.Stream}
    (w : WholeWire limits input t) :
    ∃ a : FileAt limits input t, a.span = w.span ∧ a.footer = w.footer ∧ a.schemaSize = w.schemaSize :=
  Proofs.Formats.Feather.V2.Temporal.Inversion.file w

/-- The opt-in reader returns exactly the independently witnessed tables,
retaining the original fields, all batches and the same resource limits. -/
theorem read_iff {limits : ObservationLimits} {input : KBytes} {t : MixedFlat.Timestamp.Stream} :
    Reader.read limits input = .ok t ↔ Nonempty (FileAt limits input t) := by
  refine ⟨fun h => ?_, fun ⟨w⟩ => Reader.complete w⟩
  obtain ⟨w⟩ := Reader.sound h
  obtain ⟨a, _⟩ := file w
  exact ⟨a⟩

end Silmaril.Formats.Feather.V2.Temporal.Inversion
