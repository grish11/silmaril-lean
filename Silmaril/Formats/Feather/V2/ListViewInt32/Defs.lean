module

public import Silmaril.Formats.Feather.V2.ListViewInt32.Reader.Defs
public import Silmaril.Formats.Feather.V2.MapInt32.Defs

/-! [ListView](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Schema.fbs#L102-L110)
is [tag 25](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Schema.fbs#L450-L476).
The [layout](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L633-L651)
bounds the start and end of every view, including nulls. Sizes are
lengths, with [nonnegative signs checked explicitly](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/cpp/src/arrow/array/validate.cc#L882-L900).
This profile admits one nullable ListView with a nullable signed Int32
child. LargeListView uses 64-bit words and a different tag. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.ListViewInt32

open Arrow hiding Field Row
open V1.FlatBuffers Temporal
open V1 (FBTable)
open Arrow.ListInt32 hiding Field

structure FieldAt (s : KBytes) (offset : Nat) (f : Field) where
  parent : MapInt32.BranchAt s offset 25 true 1 f.name
  shape : parent.payload.slots ≤ 0
  child : Metadata.FieldAt s parent.first ⟨f.childName, true, .primitive .int32⟩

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

/-- [Preorder](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L1318-L1322)
visits parent bitmap, offsets and sizes, then child bitmap and values. -/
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

/-- Original signed little-endian words and bitmap. Bounds apply to
hidden spans and empty views, including an empty view at the child end. -/
def ViewAt (bits offsets sizes : KBytes) (n i : Nat) (v : View) : Prop :=
  offsets.readLE (4 * i) 4 = some v.start ∧ v.start < 2^31 ∧
  sizes.readLE (4 * i) 4 = some v.size ∧ v.size < 2^31 ∧
  v.start ≤ n ∧ v.start + v.size ≤ n ∧ Body.validAt bits i = some v.valid

def ViewsAt (l : Layout) (body : KBytes) (vs : List View) : Prop :=
  l.Fits body ∧ List.Forall₂ (ViewAt (Body.sliceBuffer body l.validity)
    (Body.sliceBuffer body l.offsets) (Body.sliceBuffer body l.sizes) l.child.length)
    (List.range l.parent.length) vs ∧ vs.countP (fun v => !v.valid) = l.parent.nullCount

def logical (xs : List (Option Int32)) (v : View) : Stream.Row :=
  if v.valid then some ((xs.drop v.start).take v.size) else none

/-- Logical elements count with multiplicity, including null children. -/
def materialized (rows : List Stream.Row) : Nat :=
  (rows.map fun row => (row.getD []).length).sum

def RowsAt (l : Layout) (body : KBytes) (out : Decoded) : Prop :=
  ViewsAt l body out.views ∧
  (∃ xs, Body.ColumnWire l.child (l.column body) xs ∧ out.children = xs.map Stream.int32Slot) ∧
  out.rows = out.views.map (logical out.children)

end Silmaril.Formats.Feather.V2.ListViewInt32
