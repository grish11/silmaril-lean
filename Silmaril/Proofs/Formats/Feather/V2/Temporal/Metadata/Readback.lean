module

public import Silmaril.Formats.Feather.V2.Temporal.Metadata.Defs
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Metadata.Schema
import Silmaril.Formats.Feather.V2.Temporal.Thms
import Silmaril.Prelude.Bytes.Thms

public section

namespace Silmaril.Proofs.Formats.Feather.V2.Temporal.Metadata

open Silmaril.Formats.Arrow Silmaril.Formats.Feather.V2.Temporal
open Silmaril.Formats.Feather.V2.Temporal.Metadata

private theorem block_wire {limits : Limits} {input : KBytes}
    {fields : List MixedFlat.Timestamp.Field} {block : FileBlock} {batch : MixedFlat.Timestamp.Batch}
    (w : RecordAt limits input fields block batch) : Nonempty (RecordWire limits input fields block batch) :=
  ⟨⟨w.record, w.envelope, read_record w.metadata, w.bodyLimit, w.metadata.budget, w.rows,
    w.ordered, w.assignment, w.columns⟩⟩

theorem whole {limits : ObservationLimits} {input : KBytes} {table : MixedFlat.Timestamp.Stream}
    (w : FileAt limits input table) :
    ∃ old : WholeWire limits input table,
      old.span = w.span ∧ old.footer = w.footer ∧ old.schemaSize = w.schemaSize := by
  have cap := w.index.header.budget
  rw [KBytes.len_slice] at cap
  let out : WholeWire limits input table := {
    span := w.span, leading := w.leading, padding := w.padding, trailing := w.trailing,
    lengthWord := w.lengthWord, signedLength := w.signedLength, footerLimit := cap,
    footer := w.footer, footerMetadata := read_footer w.index,
    schemaSize := w.schemaSize, schemaPrefix := w.schemaPrefix, schemaMetadata := read_schema w.schema,
    little := w.index.schema.little, fields := w.fields, blocks := w.blocks, eos := w.eos,
    fieldLimit := w.fields.length_eq ▸ w.index.schema.budget, batchLimit := w.index.budget,
    rowLimit := w.rowLimit, cellLimit := w.cellLimit,
    records := List.Forall₂.imp (fun _ _ ⟨b⟩ => block_wire b) w.records }
  exact ⟨out, rfl, rfl, rfl⟩

theorem reads {limits : ObservationLimits} {input : KBytes} {table : MixedFlat.Timestamp.Stream}
    (w : FileAt limits input table) :
    Rel limits input table ∧ Reads limits input table.fields w.span.start 0 (16 + w.schemaSize)
      w.footer.blocks table.batches := by
  obtain ⟨old, span, footer, size⟩ := whole w
  have h := (Silmaril.Formats.Feather.V2.Temporal.read_file old).2.2.2.2
  rw [span, footer, size] at h
  exact ⟨⟨old⟩, h⟩

end Silmaril.Proofs.Formats.Feather.V2.Temporal.Metadata
