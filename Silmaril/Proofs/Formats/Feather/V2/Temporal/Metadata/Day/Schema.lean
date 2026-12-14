module

public import Silmaril.Formats.Feather.V2.Temporal.Metadata.Day.Defs
import all Silmaril.Formats.Arrow.Metadata.Defs
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Metadata.Schema

namespace Silmaril.Proofs.Formats.Feather.V2.Temporal.Metadata.Day

open Silmaril.Formats.Arrow Silmaril.Formats.Feather.V1.FlatBuffers
open Silmaril.Formats.Feather.V2.Temporal.Metadata.Day

variable {limits : Limits} {s : KBytes} {name : String}

private theorem day_field {pos : Nat} (wf : s.wf = true) (w : FieldAt s pos name) :
    (do fieldWith s (← target s pos) (readSchemaFieldType s) SchemaReader.Field.mk) =
      .ok ⟨name, true, .date .day⟩ := by
  have ty : readSchemaFieldType s 8 (view w.payload) = .ok (.date .day) := by
    simp [readSchemaFieldType, shape w.typeShape, at_slot w.unitSlot, Option.mapM, word w.day,
      SchemaReader.DateUnit.normalize, bind, Except.bind, pure, Except.pure]
  have inside := w.layout.objectBounds.2
  simp [forward w.link, fieldWith, layout wf w.layout, shape w.shape, string, text w.text, w.nameEq,
    boolean (b := true) w.nullable inside, number w.typeTag inside, link w.typeRef,
    layout wf w.typeLayout, ty, absent w.dictionary, empty w.children, empty w.custom,
    check, require, bind, Except.bind, pure, Except.pure]

private theorem day_schema {t : Silmaril.Formats.Feather.V1.FBTable} (wf : s.wf = true)
    (table : TableAt s t) (w : SchemaAt limits s t name) :
    normalizedSchema limits s (view t) = .ok (schema name) := by
  have field := day_field wf w.field
  simp only [bind, Except.bind] at field
  simp [normalizedSchema, schemaWith, schemaFields, shape w.shape, number w.endian table.objectBounds.2,
    readSchemaEndianness, elements w.vector, Nat.not_lt.mpr w.budget, empty w.custom, empty w.features,
    List.mapM_cons, field, Silmaril.Formats.Feather.V2.Temporal.Metadata.Day.schema,
    bind, Except.bind, pure, Except.pure]

public theorem read_schema (w : SchemaMessage limits s name) :
    SchemaReader.readMessage limits s = .ok (schema name) := by
  obtain ⟨msg, ⟨sch⟩⟩ := w
  rw [SchemaReader.readMessage, message_at msg (by decide)]
  exact day_schema msg.header.source msg.layout sch

public theorem read_footer {blocks : List FileBlock} (w : FooterAt limits s name blocks) :
    SchemaReader.readFileFooter limits s = .ok ⟨schema name, blocks⟩ := by
  have h := w.header
  have root : fileFooterTable limits s = .ok (view w.root) := by
    simp [fileFooterTable, h.source, Nat.not_lt.mpr h.budget, forward h.root,
      layout h.source h.layout, shape h.shape, number h.version h.layout.objectBounds.2,
      bind, Except.bind, pure, Except.pure]
  have entries := map_entries w.entries (fun i => readFileBlock s (w.first + 24 * i))
    (fun _ _ b => block_at b)
  simp [SchemaReader.readFileFooter, fileFooterWith, root, empty w.dictionaries, empty h.custom,
    link w.schemaRef, require, layout h.source w.layout, day_schema h.source w.layout w.schema,
    fileRecordBlocks, elements w.vector, Nat.not_lt.mpr w.budget, entries, bind, Except.bind,
    pure, Except.pure]

end Silmaril.Proofs.Formats.Feather.V2.Temporal.Metadata.Day
