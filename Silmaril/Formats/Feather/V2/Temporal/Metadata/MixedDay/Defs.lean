module

public import Silmaril.Formats.Feather.V2.Temporal.Metadata.Day.Defs

/-! Little-endian IPC V5 metadata with nullable DATE32 at arbitrary
positions. Schema.fbs defaults Date.unit to MILLISECOND. The DAY branch
requires an explicitly stored zero, even for an empty record. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.Temporal.Metadata.MixedDay

open Arrow V1.FlatBuffers
open V1 (FBTable)

/-- Both alternatives describe the field at the same vector entry. -/
inductive FieldAt (s : KBytes) (pos : Nat) : SchemaReader.Field → Prop where
  | mixed {f} : Metadata.FieldAt s pos f → FieldAt s pos f
  | day {name} : Day.FieldAt s pos name → FieldAt s pos ⟨name, true, .date .day⟩

structure SchemaAt (limits : Limits) (s : KBytes) (t : FBTable) (schema : SchemaReader.Schema) where
  first : Nat
  shape : t.slots ≤ 4
  endian : ScalarField s t 0 2 0
  little : schema.endianness = .little
  vector : VectorAt s t 1 4 4 first schema.fields.length
  budget : schema.fields.length ≤ limits.fields
  custom : EmptyVector s t 2 4
  features : EmptyVector s t 3 8
  fields : List.Forall₂ (fun i f => FieldAt s (first + 4 * i) f)
    (List.range schema.fields.length) schema.fields

def SchemaMessage (limits : Limits) (s : KBytes) (schema : SchemaReader.Schema) : Prop :=
  ∃ msg : MessageAt limits s 1 0, Nonempty (SchemaAt limits s msg.payload schema)

structure FooterAt (limits : Limits) (s : KBytes) (footer : SchemaReader.FileFooter) where
  root : FBTable
  payload : FBTable
  first : Nat
  header : RootAt limits s root
  schemaRef : RefField s root 1 (some payload.start)
  layout : TableAt s payload
  schema : SchemaAt limits s payload footer.schema
  dictionaries : EmptyVector s root 2 24
  vector : VectorAt s root 3 24 8 first footer.blocks.length
  budget : footer.blocks.length ≤ limits.batches
  blocks : List.Forall₂ (fun i block => BlockAt s (first + 24 * i) block)
    (List.range footer.blocks.length) footer.blocks

end Silmaril.Formats.Feather.V2.Temporal.Metadata.MixedDay
