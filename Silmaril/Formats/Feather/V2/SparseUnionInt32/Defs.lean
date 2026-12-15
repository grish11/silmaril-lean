module

public import Silmaril.Formats.Feather.V2.SparseUnionInt32.Reader.Defs
public import Silmaril.Formats.Feather.V2.MapInt32.Defs

/-! [Union](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Schema.fbs#L148-L157)
has [tag 14](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Schema.fbs#L450-L464).
Sparse mode may be elided. Without typeIds the selectors are child
ordinals. A supplied vector must give the two distinct codes in
child order. Codes are in [0, 127] as in
[UnionType](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/cpp/src/arrow/type.cc#L1240-L1252)
and [kMaxTypeCode](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/cpp/src/arrow/type.h#L1448).
The parent and both Int32 arms must be marked nullable. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.SparseUnionInt32

open Arrow hiding Field Row
open V1.FlatBuffers Temporal
open V1 (FBTable)
open Arrow.ListInt32 hiding Field

/-- Absence means ordinal IDs. Present IDs occupy two signed Int32
words. Field.Valid excludes negative and out-of-domain bit patterns. -/
inductive CodesAt (s : KBytes) (ty : FBTable) : Nat → Nat → Prop where
  | ordinal : FieldAbsent s ty 1 → CodesAt s ty 0 1
  | explicit {first a b : Nat} : Metadata.VectorAt s ty 1 4 4 first 2 →
      s.readLE first 4 = some a → s.readLE (first + 4) 4 = some b → CodesAt s ty a b

structure FieldAt (s : KBytes) (offset : Nat) (f : Field) where
  parent : MapInt32.BranchAt s offset 14 true 2 f.name
  shape : parent.payload.slots ≤ 2
  mode : ScalarField s parent.payload 0 2 0
  ids : CodesAt s parent.payload f.leftId f.rightId
  valid : f.Valid
  left : Metadata.FieldAt s parent.first ⟨f.leftName, true, .primitive .int32⟩
  right : Metadata.FieldAt s (parent.first + 4) ⟨f.rightName, true, .primitive .int32⟩

structure SchemaAt (limits : Limits) (s : KBytes) (t : FBTable) (f : Field) where
  first : Nat
  shape : t.slots ≤ 4
  endian : ScalarField s t 0 2 0
  vector : Metadata.VectorAt s t 1 4 4 first 1
  budget : 1 ≤ limits.fields
  custom : Metadata.EmptyVector s t 2 4
  features : Metadata.EmptyVector s t 3 8
  field : FieldAt s first f

def SchemaBytes (limits : Limits) (s : KBytes) (f : Field) : Prop :=
  ∃ msg : Metadata.MessageAt limits s 1 0, Nonempty (SchemaAt limits s msg.payload f)

/-- In [V5](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Schema.fbs#L49-L50)
the parent contributes only type IDs in Sparse mode.
[Preorder](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L1318-L1322)
then visits the two child bitmap/data pairs. -/
def record (layout : Layout) : RecordBatch :=
  ⟨layout.parent.length, [layout.parent, layout.left, layout.right], layout.buffers⟩

/-- Original envelope, padded metadata and body extent. Payload and
running budgets are separate so that refusal can use the same frame. -/
structure FrameAt (limits : Stream.Limits) (input : KBytes) (offset size length : Nat)
    (layout : Layout) where
  source : input.wf = true
  envelope : EnvelopeWire limits.ipc input.toList offset (.metadata size)
  metadata : Metadata.BatchAt { limits.ipc with fields := min 3 limits.ipc.fields }
    (input.slice (offset + 8) size) (record layout) length
  aligned : (offset + 8 + size) % 8 = 0
  padded : length % 8 = 0
  bound : length ≤ limits.ipc.bodyBytes
  inside : offset + 8 + size + length ≤ input.len

/-- The original signed selector names an arm. Its value, possibly
null, comes from the same row index in that arm. -/
def Slot (f : Field) (ids : KBytes) (xs ys : List (Option Int32)) (i : Nat) (r : Row) : Prop :=
  ids.readLE i 1 = some (f.code r.arm) ∧
    (match r.arm with | .left => xs | .right => ys)[i]? = some r.value

/-- Both complete columns bind every validity bit, null count and
signed word, including cells that no selector uses. -/
def RowsAt (f : Field) (l : Layout) (body : KBytes) (rows : List Row) : Prop :=
  f.Valid ∧ l.Fits body ∧ ∃ xs ys : Column,
    Body.ColumnWire l.left (l.child body .left) xs ∧
    Body.ColumnWire l.right (l.child body .right) ys ∧
    List.Forall₂ (Slot f (Body.sliceBuffer body l.ids)
      (xs.map Stream.int32Slot) (ys.map Stream.int32Slot)) (List.range l.parent.length) rows

end Silmaril.Formats.Feather.V2.SparseUnionInt32
