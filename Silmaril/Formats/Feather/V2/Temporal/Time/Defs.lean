module

public import Silmaril.Formats.Feather.V2.Temporal.Time.Reader.Defs
public import Silmaril.Formats.Feather.V2.Temporal.Metadata.Defs

/-! Independent nullable Time metadata and signed slots. Physical
membership includes masked words and permits out-of-day counts. The
[fixed-width layout](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L351-L370)
has a validity buffer and a values buffer in that order. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.Temporal.Time

open Arrow V1.FlatBuffers
open V1 (FBTable)

/-- A stored zero is different from omission. Both Time defaults are nonzero. -/
inductive OptionalWord (s : KBytes) (t : FBTable) (slot width : Nat) : Option Nat → Prop where
  | absent : SlotAt s t slot width none → OptionalWord s t slot width none
  | stored {pos n} : SlotAt s t slot width (some pos) → s.readLE pos width = some n →
      OptionalWord s t slot width (some n)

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
  typeTag : ScalarField s field 2 1 9
  typeRef : RefField s field 3 (some payload.start)
  typeLayout : TableAt s payload
  typeShape : payload.slots ≤ 2
  unit : Option Nat
  bits : Option Nat
  unitSlot : OptionalWord s payload 0 2 unit
  widthSlot : OptionalWord s payload 1 4 bits
  unitEq : unit.getD 1 = f.unit.code
  widthEq : bits.getD 32 = 8 * byteWidth f.unit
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

def Slot (u : TimeUnit) (bitmap data : KBytes) (i : Nat) (x : Option Int) : Prop :=
  ∃ valid word, Body.validAt bitmap i = some valid ∧
    data.readLE (byteWidth u * i) (byteWidth u) = some word ∧
    x = if valid then some (signed u word) else none

def Valid (u : TimeUnit) (xs : Counts) : Prop :=
  ∀ x, some x ∈ xs → InDay u x

def record (xs : Counts) (bitmap data : Buffer) : RecordBatch :=
  ⟨xs.length, [⟨xs.length, xs.countP Option.isNone⟩], [bitmap, data]⟩

structure BodyAt (limits : Limits) (body : KBytes) (u : TimeUnit) (xs : Counts)
    (bitmap data : Buffer) : Prop where
  rows : xs.length ≤ limits.rows
  source : body.wf = true
  aligned : body.len % 8 = 0
  size : body.len ≤ limits.bodyBytes
  ordered : BuffersFit body.len 0 [bitmap, data]
  bits : bitmap.length = 0 ∨ xs.length ≤ 8 * bitmap.length
  words : byteWidth u * xs.length ≤ data.length
  slots : List.Forall₂ (Slot u (Body.sliceBuffer body bitmap) (Body.sliceBuffer body data))
    (List.range xs.length) xs

structure RecordAt (limits : Limits) (msg body : KBytes) (u : TimeUnit) (xs : Counts) where
  bitmap : Buffer
  data : Buffer
  metadata : Metadata.BatchAt limits msg (record xs bitmap data) body.len
  payload : BodyAt limits body u xs bitmap data

end Silmaril.Formats.Feather.V2.Temporal.Time
