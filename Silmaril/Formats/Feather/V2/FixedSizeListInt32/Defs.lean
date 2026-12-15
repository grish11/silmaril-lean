module

public import Silmaril.Formats.Feather.V2.FixedSizeListInt32.Reader.Defs
public import Silmaril.Formats.Feather.V2.Temporal.Metadata.Defs

/-! One nullable [FixedSizeList](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Schema.fbs#L113-L116)
with one nullable signed Int32 child. The little-endian schema and
uncompressed V5 record are IPC messages usable inside a Feather V2 file.
File index validation is outside this relation. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.FixedSizeListInt32

open Arrow hiding Field
open V1.FlatBuffers Temporal
open V1 (FBTable)
open Arrow.ListInt32 hiding Field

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
  typeTag : ScalarField s field 2 1 16
  typeRef : RefField s field 3 (some payload.start)
  typeLayout : TableAt s payload
  typeShape : payload.slots ≤ 1
  width : ScalarField s payload 0 4 f.listSize
  dictionary : FieldAbsent s field 4
  first : Nat
  children : Metadata.VectorAt s field 5 4 4 first 1
  child : Metadata.FieldAt s first ⟨f.childName, true, .primitive .int32⟩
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

/-- Byte geometry before the signed-size check. An absent word is zero. -/
def SchemaBytes (limits : Limits) (s : KBytes) (f : Field) : Prop :=
  ∃ msg : Metadata.MessageAt limits s 1 0, Nonempty (SchemaAt limits s msg.payload f)

/-- [Preorder](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Message.fbs#L91-L100)
with parent validity, child validity and child values. There is no offset buffer. -/
def record (layout : Layout) : RecordBatch :=
  ⟨layout.parent.length, [layout.parent, layout.child], layout.buffers⟩

/-- Original envelope, padded metadata and body extent. Payload and
running budgets are separate so that refusal can use the same frame. -/
structure FrameAt (limits : Stream.Limits) (input : KBytes) (offset size length : Nat)
    (layout : Layout) where
  source : input.wf = true
  envelope : EnvelopeWire limits.ipc input.toList offset (.metadata size)
  metadata : Metadata.BatchAt { limits.ipc with fields := min 2 limits.ipc.fields }
    (input.slice (offset + 8) size) (record layout) length
  aligned : (offset + 8 + size) % 8 = 0
  padded : length % 8 = 0
  bound : length ≤ limits.ipc.bodyBytes
  inside : offset + 8 + size + length ≤ input.len

/-- The parent bit gates observation of the entire slice. A cleared
bit imposes no extra condition on the child bits or values in that slice. -/
def Slot (width : Nat) (bits : KBytes) (xs : List (Option Int32)) (i : Nat) (row : Stream.Row) : Prop :=
  ∃ valid, Body.validAt bits i = some valid ∧
    row = if valid then some (xs.extract (i * width) ((i + 1) * width)) else none

/-- Both validity descriptors occupy their preorder slots. Zero bitmap
bytes denote all-valid. The two counts include every physical slot. -/
def RowsAt (width : Nat) (l : Layout) (body : KBytes) (rows : List Stream.Row) : Prop :=
  let bits := Body.sliceBuffer body l.parentValidity
  width < 2^31 ∧ l.child.length = l.parent.length * width ∧ BuffersFit body.len 0 l.buffers ∧
  Body.BitmapExtent bits l.parent.length ∧ rows.countP Option.isNone = l.parent.nullCount ∧
  ∃ physical, Body.ColumnWire l.child (l.childBuffers body) physical ∧
    List.Forall₂ (Slot width bits (physical.map Stream.int32Slot)) (List.range l.parent.length) rows

end Silmaril.Formats.Feather.V2.FixedSizeListInt32
