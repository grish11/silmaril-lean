module

public import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Defs
import Silmaril.Proofs.Formats.Feather.V2.Temporal.MixedDay.Column
import Silmaril.Proofs.Formats.Feather.V2.Temporal.MixedDay.File

/-! Independent bytes imply matching logical schemas and ordered native
record reads with the physical layout. A separate DATE observation on
the same node and buffers interprets each nullable DAY position. -/

public section

namespace Silmaril.Formats.Feather.V2.Temporal.MixedDay

open Arrow

theorem no_millisecond (name : String) (nullable : Bool) (f : MixedFlat.Timestamp.Field) :
    ¬ Storage ⟨name, nullable, .date .millisecond⟩ f := by
  intro h
  cases h with | mixed h => cases h

theorem labels {f : SchemaReader.Field} {g : MixedFlat.Timestamp.Field} (h : Storage f g) :
    f.name = g.name ∧ f.nullable = g.nullable := by
  cases h with
  | mixed h => cases h <;> exact ⟨rfl, rfl⟩
  | day => exact ⟨rfl, rfl⟩

/-- Interpret a DAY field of an independently witnessed mixed body. -/
theorem day_at {limits : Limits} {rows : Nat} {body : KBytes}
    {logical : List SchemaReader.Field} {fields : List MixedFlat.Timestamp.Field}
    {groups : List (MixedFlat.Group rows)} {columns : List MixedFlat.Timestamp.Column}
    (wf : body.wf = true) (size : body.len ≤ limits.bodyBytes) (cap : rows ≤ limits.rows)
    (binding : List.Forall₂ Storage logical fields)
    (ordered : BuffersFit body.len 0 (groups.flatMap MixedFlat.Group.buffers))
    (wire : ColumnsWire body fields groups columns)
    {i : Nat} {name : String} (atDay : logical[i]? = some ⟨name, true, .date .day⟩) :
    DayRead limits body groups columns i :=
  Proofs.Formats.Feather.V2.Temporal.MixedDay.day_at wf size cap binding ordered wire atDay

variable {limits : ObservationLimits} {input : KBytes}
  {schema : SchemaReader.Schema} {storage : MixedFlat.Timestamp.Stream}

/-- Both normalized parsers, original record envelopes and MixedFlat.Timestamp.readRecord
through the pre-footer marker. The top-level mixed binder is not invoked. -/
theorem reads (w : FileAt limits input schema storage) :
    FileReader.readFooterSpan limits.ipc input = .ok w.span ∧
    SchemaReader.readFileFooter limits.ipc (input.slice w.span.start w.span.length) = .ok ⟨schema, w.blocks⟩ ∧
    readEnvelope limits.ipc input 8 = .ok (.metadata w.schemaSize) ∧
    SchemaReader.readMessage limits.ipc (input.slice 16 w.schemaSize) = .ok schema ∧
    w.blocks.length = storage.batches.length ∧
    Reads limits input storage.fields w.span.start 0 (16 + w.schemaSize) w.blocks storage.batches :=
  Proofs.Formats.Feather.V2.Temporal.MixedDay.reads w

/-- Rectangular storage and native date decoding at every DAY position
in the same ordered assignment for this batch. -/
theorem batch (w : FileAt limits input schema storage) (j : Nat) (hj : j < storage.batches.length) :
    let b := w.blocks[j]'(w.records.length_eq.symm ▸ hj)
    let t := storage.batches[j]
    List.Forall₂ (ColumnShape t.rowCount) storage.fields t.columns ∧
      ∃ r : Metadata.RecordAt limits.ipc input storage.fields b t,
        ∀ i name, schema.fields[i]? = some ⟨name, true, .date .day⟩ →
          DayRead limits.ipc (input.slice (b.offset + b.metadataLength) b.bodyLength)
            r.assignment.groups t.columns i :=
  Proofs.Formats.Feather.V2.Temporal.MixedDay.batch w j hj

/-- The logical schema and physical slots, including batch cuts, are uniquely determined. -/
theorem unique {other : SchemaReader.Schema} {more : MixedFlat.Timestamp.Stream}
    (a : FileAt limits input schema storage) (b : FileAt limits input other more) :
    schema = other ∧ storage = more :=
  Proofs.Formats.Feather.V2.Temporal.MixedDay.unique a b

end Silmaril.Formats.Feather.V2.Temporal.MixedDay
