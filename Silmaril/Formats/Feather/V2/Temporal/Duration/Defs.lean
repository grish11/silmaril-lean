module

public import Silmaril.Formats.Feather.V2.Temporal.Duration.Reader.Defs
public import Silmaril.Formats.Feather.V2.Temporal.Time.Defs
public import Silmaril.Formats.Feather.V2.Temporal.Date64.Defs

/-! The [Arrow type binding](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/cpp/src/arrow/type.h#L1891-L1905)
uses signed INT64 storage for every Duration unit. The schema gives
the words their meaning. The record witness below contains only
metadata, buffer bounds, bitmap bits and physical slots. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.Temporal.Duration

open Arrow V1.FlatBuffers
open V1 (FBTable)

/-- Type tag 18 and a single optional TimeUnit scalar. -/
structure FieldAt (s : KBytes) (offset : Nat) (f : Field) where
  field : FBTable
  payload : FBTable
  label : Option String
  link : UOffset s offset field.start
  layout : TableAt s field
  shape : field.slots ≤ 7
  text : Metadata.TextAt s field 0 label
  nameEq : label.getD "" = f.name
  nullable : ScalarField s field 1 1 1
  typeTag : ScalarField s field 2 1 18
  typeRef : RefField s field 3 (some payload.start)
  typeLayout : TableAt s payload
  typeShape : payload.slots ≤ 1
  unit : Option Nat
  unitSlot : Time.OptionalWord s payload 0 2 unit
  unitEq : unit.getD 1 = f.unit.code
  dictionary : FieldAbsent s field 4
  children : Metadata.EmptyVector s field 5 4
  custom : Metadata.EmptyVector s field 6 4

structure SchemaAt (limits : Limits) (s : KBytes) (t : FBTable) (f : Field) where
  first : Nat
  shape : t.slots ≤ 4
  endian : ScalarField s t 0 2 0
  vector : Metadata.VectorAt s t 1 4 4 first 1
  budget : 1 ≤ limits.fields
  custom : Metadata.EmptyVector s t 2 4
  features : Metadata.EmptyVector s t 3 8
  field : FieldAt s first f

def SchemaMessage (limits : Limits) (s : KBytes) (f : Field) : Prop :=
  ∃ msg : Metadata.MessageAt limits s 1 0, Nonempty (SchemaAt limits s msg.payload f)

/-- Share the nullable signed eight-byte layout only. Neither DATE64's
whole-day predicate nor a Time-of-day range occurs in this witness. -/
abbrev RecordAt (limits : Limits) (msg body : KBytes) (xs : Counts) :=
  Date64.RecordAt limits msg body xs

end Silmaril.Formats.Feather.V2.Temporal.Duration
