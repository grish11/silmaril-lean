module

public import Silmaril.Formats.Feather.V2.Decimal128.Reader.Defs
public import Silmaril.Formats.Feather.V2.Temporal.Time.Defs

/-! Independent nullable [Decimal metadata](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Schema.fbs#L225-L239)
and uncompressed RecordBatch slots. The sole field has union tag 7.
Physical membership includes every signed coefficient, regardless of
whether its magnitude fits the declared number of digits. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.Decimal128

open Arrow V1.FlatBuffers Temporal
open V1 (FBTable)

/-- Raw scale and precision default to zero. A missing precision therefore
fails admission. Within a Decimal table only width defaults to 128. -/
def ParametersAt (precision scale : Nat) (width : Option Nat) (params : Parameters) : Prop :=
  width.getD 128 = 128 ∧ (1 ≤ precision ∧ precision ≤ 38) ∧
    params = ⟨Int32.ofNat precision, Int32.ofNat scale⟩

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
  typeTag : ScalarField s field 2 1 7
  typeRef : RefField s field 3 (some payload.start)
  typeLayout : TableAt s payload
  typeShape : payload.slots ≤ 3
  precision : Nat
  scale : Nat
  width : Option Nat
  precisionSlot : ScalarField s payload 0 4 precision
  scaleSlot : ScalarField s payload 1 4 scale
  widthSlot : Time.OptionalWord s payload 2 4 width
  params : ParametersAt precision scale width f.params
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

def record (xs : Coefficients) (bitmap data : Buffer) : RecordBatch :=
  ⟨xs.length, [⟨xs.length, xs.countP Option.isNone⟩], [bitmap, data]⟩

/-- Each physical slot contains sixteen little-endian bytes. The validity
bit selects whether their signed interpretation is observable. -/
def Slot (bitmap data : KBytes) (i : Nat) (x : Option Int) : Prop :=
  ∃ valid word, Body.validAt bitmap i = some valid ∧ data.readLE (16 * i) 16 = some word ∧
    x = if valid then some (signedValue 16 word) else none

/-- Original metadata, descriptors, bitmap and signed words. Even a
physically well-formed record can contain a coefficient outside the precision. -/
structure RecordAt (limits : Limits) (msg body : KBytes) (xs : Coefficients) where
  bitmap : Buffer
  data : Buffer
  metadata : Metadata.BatchAt limits msg (record xs bitmap data) body.len
  source : body.wf = true
  aligned : body.len % 8 = 0
  size : body.len ≤ limits.bodyBytes
  ordered : BuffersFit body.len 0 [bitmap, data]
  bits : bitmap.length = 0 ∨ xs.length ≤ 8 * bitmap.length
  words : 16 * xs.length ≤ data.length
  slots : List.Forall₂ (Slot (Body.sliceBuffer body bitmap) (Body.sliceBuffer body data))
    (List.range xs.length) xs

/-- Precision bounds the unscaled integer. Scale never changes the
coefficient, the magnitude check or the validity bitmap. -/
def FitsPrecision (params : Parameters) (xs : Coefficients) : Prop :=
  ∀ n, some n ∈ xs → n.natAbs < 10 ^ params.precision.toInt.toNat

end Silmaril.Formats.Feather.V2.Decimal128
