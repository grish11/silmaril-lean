module

public import Silmaril.Formats.Feather.V2.Temporal.Metadata.Defs

/-! One nullable DATE32 field in both locations of a little-endian IPC V5
file. Schema.fbs assigns DAY code 0 but defaults Date.unit to MILLISECOND.
Consequently a default-zero ScalarField would be insufficient here. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.Temporal.Metadata.Day

open Arrow V1.FlatBuffers
open V1 (FBTable)

def schema (name : String) : SchemaReader.Schema := ⟨.little, [⟨name, true, .date .day⟩]⟩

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
  unitPos : Nat
  unitSlot : SlotAt s payload 0 2 (some unitPos)
  day : s.readLE unitPos 2 = some 0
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

structure FooterAt (limits : Limits) (s : KBytes) (name : String) (blocks : List FileBlock) where
  root : FBTable
  payload : FBTable
  first : Nat
  header : RootAt limits s root
  schemaRef : RefField s root 1 (some payload.start)
  layout : TableAt s payload
  schema : SchemaAt limits s payload name
  dictionaries : EmptyVector s root 2 24
  vector : VectorAt s root 3 24 8 first blocks.length
  budget : blocks.length ≤ limits.batches
  entries : List.Forall₂ (fun i block => BlockAt s (first + 24 * i) block)
    (List.range blocks.length) blocks

end Silmaril.Formats.Feather.V2.Temporal.Metadata.Day
