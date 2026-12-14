module

public import Silmaril.Formats.Feather.V2.Temporal.Metadata.Defs
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Inversion.Record
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Inversion.Schema
import Silmaril.Formats.Feather.V2.Temporal.Metadata.Thms

public section

namespace Silmaril.Proofs.Formats.Feather.V2.Temporal.Inversion

open Silmaril.Formats.Arrow Silmaril.Formats.Feather.V2.Temporal
open Silmaril.Formats.Feather.V2.Temporal.Metadata

private theorem excludes_date {limits : Limits} {s : KBytes} {t : Formats.Feather.V1.FBTable}
    {sch : SchemaReader.Schema} (w : SchemaAt limits s t sch) :
    ∀ f ∈ sch.fields, ∀ d, f.type ≠ .date d := by
  intro f mem d eq
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
  obtain ⟨field⟩ := w.fields.get (by simpa using hi) hi
  have kind := field.kind
  erw [eq] at kind
  generalize field.tag = tag at kind
  cases kind

theorem schema_iff {limits : Limits} {s : KBytes} {sch : SchemaReader.Schema} :
    SchemaMessage limits s sch ↔ SchemaReader.readMessage limits s = .ok sch ∧
      sch.endianness = .little ∧ ∀ f ∈ sch.fields, ∀ d, f.type ≠ .date d := by
  constructor
  · intro wire
    obtain ⟨msg, ⟨w⟩⟩ := wire
    exact ⟨read_schema ⟨msg, ⟨w⟩⟩, w.little, excludes_date w⟩
  · rintro ⟨h, little, supported⟩
    exact schema_message little supported h

theorem footer_iff {limits : Limits} {s : KBytes} {f : SchemaReader.FileFooter} :
    Nonempty (FooterAt limits s f) ↔ SchemaReader.readFileFooter limits s = .ok f ∧
      f.schema.endianness = .little ∧ ∀ field ∈ f.schema.fields, ∀ d, field.type ≠ .date d := by
  constructor
  · rintro ⟨w⟩
    exact ⟨read_footer w, w.schema.little, excludes_date w.schema⟩
  · rintro ⟨h, little, supported⟩
    exact footer little supported h

private theorem block {l : Limits} {s : KBytes} {fs : List MixedFlat.Timestamp.Field}
    {b : FileBlock} {x : MixedFlat.Timestamp.Batch} (w : RecordWire l s fs b x) :
    Nonempty (RecordAt l s fs b x) := by
  obtain ⟨msg⟩ := record w.message
  exact ⟨⟨w.record, w.envelope, msg, w.bodyLimit, w.rows, w.ordered, w.assignment, w.columns⟩⟩

theorem file {limits : ObservationLimits} {input : KBytes} {t : MixedFlat.Timestamp.Stream}
    (w : WholeWire limits input t) :
    ∃ a : FileAt limits input t, a.span = w.span ∧ a.footer = w.footer ∧ a.schemaSize = w.schemaSize := by
  have supported : ∀ f ∈ w.footer.schema.fields, ∀ d, f.type ≠ .date d := by
    intro f mem d
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
    have bound := w.fields.get hi (w.fields.length_eq ▸ hi)
    have kinds {src dst} (h : FieldWire src dst) : src.type ≠ .date d := by cases h <;> simp
    exact kinds bound
  obtain ⟨index⟩ := footer w.little supported w.footerMetadata
  let out : FileAt limits input t := {
    span := w.span, leading := w.leading, padding := w.padding, trailing := w.trailing,
    lengthWord := w.lengthWord, signedLength := w.signedLength,
    footer := w.footer, index := index, schemaSize := w.schemaSize, schemaPrefix := w.schemaPrefix,
    schema := schema_message w.little supported w.schemaMetadata, fields := w.fields,
    blocks := w.blocks, eos := w.eos, rowLimit := w.rowLimit, cellLimit := w.cellLimit,
    records := List.Forall₂.imp (fun _ _ ⟨r⟩ => block r) w.records }
  exact ⟨out, rfl, rfl, rfl⟩

end Silmaril.Proofs.Formats.Feather.V2.Temporal.Inversion
