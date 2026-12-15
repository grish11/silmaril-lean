module

public import Silmaril.Formats.Feather.V2.Temporal.Metadata.Date64.Mixed.Defs
import all Silmaril.Formats.Arrow.Metadata.Defs
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Metadata.MixedDay.Schema
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Metadata.Date64.Schema

namespace Silmaril.Proofs.Formats.Feather.V2.Temporal.Metadata.Date64.Mixed

open Silmaril.Formats.Arrow Silmaril.Formats.Feather.V1.FlatBuffers
open Silmaril.Formats.Feather.V1 (FBTable)
open Silmaril.Formats.Feather.V2.Temporal.Metadata.Date64.Mixed

variable {s : KBytes} {t : FBTable} {limits : Limits}

private theorem entry {pos : Nat} {f : SchemaReader.Field} (wf : s.wf = true)
    (h : FieldAt s pos f) :
    (do fieldWith s (← target s pos) (readSchemaFieldType s) SchemaReader.Field.mk) = .ok f := by
  cases h with
  | mixed w => exact Metadata.MixedDay.entry wf w
  | millis w => exact millisecond_field wf w

private theorem schema_at {schema : SchemaReader.Schema} (wf : s.wf = true)
    (table : TableAt s t) (w : SchemaAt limits s t schema) :
    normalizedSchema limits s (view t) = .ok schema := by
  have fields := map_entries w.fields (fun i => do
    fieldWith s (← target s (w.first + 4 * i)) (readSchemaFieldType s) SchemaReader.Field.mk)
    (fun _ _ h => entry wf h)
  simp only [bind, Except.bind] at fields
  simp [normalizedSchema, schemaWith, schemaFields, shape w.shape, number w.endian table.objectBounds.2,
    readSchemaEndianness, elements w.vector, Nat.not_lt.mpr w.budget, empty w.custom, empty w.features,
    fields, ← w.little, bind, Except.bind, pure, Except.pure]

public theorem read_schema {schema : SchemaReader.Schema} (w : SchemaMessage limits s schema) :
    SchemaReader.readMessage limits s = .ok schema := by
  obtain ⟨msg, ⟨sch⟩⟩ := w
  rw [SchemaReader.readMessage, message_at msg (by decide)]
  exact schema_at msg.header.source msg.layout sch

end Silmaril.Proofs.Formats.Feather.V2.Temporal.Metadata.Date64.Mixed
