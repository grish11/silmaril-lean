module

public import Silmaril.Formats.Feather.V2.Temporal.Metadata.Defs

/-! One nullable little-endian DATE64 field in IPC V5. The
[pinned Date table](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Schema.fbs#L241-L254)
defaults to MILLISECOND, code 1. An explicit zero means DAY. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.Temporal.Metadata.Date64

open Arrow V1.FlatBuffers
open V1 (FBTable)

def schema (name : String) : SchemaReader.Schema := ⟨.little, [⟨name, true, .date .millisecond⟩]⟩

structure FieldAt (s : KBytes) (offset : Nat) (name : String) where
  field : FBTable
  payload : FBTable
  label : Option String
  link : UOffset s offset field.start
  layout : TableAt s field
  shape : field.slots ≤ 7
  text : TextAt s field 0 label
  nameEq : label.getD "" = name
  nullable : ScalarField s field 1 1 1
  typeTag : ScalarField s field 2 1 8
  typeRef : RefField s field 3 (some payload.start)
  typeLayout : TableAt s payload
  typeShape : payload.slots ≤ 1
  unitSlot : SlotAt s payload 0 2 none ∨
    ∃ pos, SlotAt s payload 0 2 (some pos) ∧ s.readLE pos 2 = some 1
  dictionary : FieldAbsent s field 4
  children : EmptyVector s field 5 4
  custom : EmptyVector s field 6 4

structure SchemaAt (limits : Limits) (s : KBytes) (t : FBTable) (name : String) where
  first : Nat
  shape : t.slots ≤ 4
  endian : ScalarField s t 0 2 0
  vector : VectorAt s t 1 4 4 first 1
  budget : 1 ≤ limits.fields
  custom : EmptyVector s t 2 4
  features : EmptyVector s t 3 8
  field : FieldAt s first name

def SchemaMessage (limits : Limits) (s : KBytes) (name : String) : Prop :=
  ∃ msg : MessageAt limits s 1 0, Nonempty (SchemaAt limits s msg.payload name)

end Silmaril.Formats.Feather.V2.Temporal.Metadata.Date64
