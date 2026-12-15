module

public import Silmaril.Formats.Feather.V2.Temporal.Metadata.MixedDay.Defs
public import Silmaril.Formats.Feather.V2.Temporal.Metadata.Date64.Defs

/-! Independent positional Schema for nullable DATE/DAY and
DATE/MILLISECOND alongside the existing mixed fields. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.Temporal.Metadata.Date64.Mixed

open Arrow V1.FlatBuffers
open V1 (FBTable)

/-- Both alternatives describe the field at the same vector entry. -/
inductive FieldAt (s : KBytes) (pos : Nat) : SchemaReader.Field → Prop where
  | mixed {f} : Metadata.MixedDay.FieldAt s pos f → FieldAt s pos f
  | millis {name} : Date64.FieldAt s pos name → FieldAt s pos ⟨name, true, .date .millisecond⟩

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

end Silmaril.Formats.Feather.V2.Temporal.Metadata.Date64.Mixed
