module

public import Silmaril.Formats.Feather.V2.Temporal.Metadata.Date64.Defs
import all Silmaril.Formats.Arrow.Metadata.Defs
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Metadata.Schema

namespace Silmaril.Proofs.Formats.Feather.V2.Temporal.Metadata.Date64

open Silmaril.Formats.Arrow Silmaril.Formats.Feather.V1.FlatBuffers
open Silmaril.Formats.Feather.V2.Temporal.Metadata.Date64

variable {limits : Limits} {s : KBytes} {name : String}

private theorem millisecond_field {pos : Nat} (wf : s.wf = true) (w : FieldAt s pos name) :
    (do fieldWith s (← target s pos) (readSchemaFieldType s) SchemaReader.Field.mk) =
      .ok ⟨name, true, .date .millisecond⟩ := by
  have ty : readSchemaFieldType s 8 (view w.payload) = .ok (.date .millisecond) := by
    rcases w.unitSlot with missing | ⟨_, present, value⟩
    · simp [readSchemaFieldType, shape w.typeShape, at_slot missing, Option.mapM,
        SchemaReader.DateUnit.normalize, bind, Except.bind, pure, Except.pure]
    · simp [readSchemaFieldType, shape w.typeShape, at_slot present, Option.mapM, word value,
        SchemaReader.DateUnit.normalize, bind, Except.bind, pure, Except.pure]
  have inside := w.layout.objectBounds.2
  simp [forward w.link, fieldWith, layout wf w.layout, shape w.shape, string, text w.text, w.nameEq,
    boolean (b := true) w.nullable inside, number w.typeTag inside, link w.typeRef,
    layout wf w.typeLayout, ty, absent w.dictionary, empty w.children, empty w.custom,
    check, require, bind, Except.bind, pure, Except.pure]

private theorem millisecond_schema {t : Silmaril.Formats.Feather.V1.FBTable} (wf : s.wf = true)
    (table : TableAt s t) (w : SchemaAt limits s t name) :
    normalizedSchema limits s (view t) = .ok (schema name) := by
  have field := millisecond_field wf w.field
  simp only [bind, Except.bind] at field
  simp [normalizedSchema, schemaWith, schemaFields, shape w.shape, number w.endian table.objectBounds.2,
    readSchemaEndianness, elements w.vector, Nat.not_lt.mpr w.budget, empty w.custom, empty w.features,
    List.mapM_cons, field, Silmaril.Formats.Feather.V2.Temporal.Metadata.Date64.schema,
    bind, Except.bind, pure, Except.pure]

public theorem read_schema (w : SchemaMessage limits s name) :
    SchemaReader.readMessage limits s = .ok (schema name) := by
  obtain ⟨msg, ⟨sch⟩⟩ := w
  rw [SchemaReader.readMessage, message_at msg (by decide)]
  exact millisecond_schema msg.header.source msg.layout sch

end Silmaril.Proofs.Formats.Feather.V2.Temporal.Metadata.Date64
