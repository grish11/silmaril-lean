module

public import Silmaril.Formats.Feather.V2.LargeListViewInt32.Reader.Defs
public import Silmaril.Formats.Feather.V2.ListViewInt32.Defs

/-! [LargeListView](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Schema.fbs#L102-L111)
is [tag 26](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Schema.fbs#L450-L476).
The [layout](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L633-L651)
has signed 64-bit offsets and sizes. Every start and end must fit, even
at nulls. Sizes are lengths, with [nonnegative signs checked explicitly](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/cpp/src/arrow/array/validate.cc#L882-L900).
The parent and its sole signed Int32 child are nullable here. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.LargeListViewInt32

open Arrow hiding Field Row
open V1.FlatBuffers Temporal
open V1 (FBTable)
open Arrow.ListInt32 hiding Field

structure FieldAt (s : KBytes) (offset : Nat) (f : Field) where
  parent : MapInt32.BranchAt s offset 26 true 1 f.name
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

/- The [IPC regions and preorder](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L1307-L1322)
use the same two nodes and five descriptors as ListView. FrameAt binds
these before checking the width-specific payload geometry. -/
open ListViewInt32 (Layout View Decoded logical)

/-- Original signed little-endian words and bitmap. Bounds apply to
hidden spans and empty views, including an empty view at the child end. -/
def ViewAt (bits offsets sizes : KBytes) (n i : Nat) (v : View) : Prop :=
  offsets.readLE (8 * i) 8 = some v.start ∧ v.start < 2^63 ∧
  sizes.readLE (8 * i) 8 = some v.size ∧ v.size < 2^63 ∧
  v.start ≤ n ∧ v.start + v.size ≤ n ∧ Body.validAt bits i = some v.valid

def ViewsAt (l : Layout) (body : KBytes) (vs : List View) : Prop :=
  Geometry l body ∧ List.Forall₂ (ViewAt (Body.sliceBuffer body l.validity)
    (Body.sliceBuffer body l.offsets) (Body.sliceBuffer body l.sizes) l.child.length)
    (List.range l.parent.length) vs ∧ vs.countP (fun v => !v.valid) = l.parent.nullCount

def RowsAt (l : Layout) (body : KBytes) (out : Decoded) : Prop :=
  ViewsAt l body out.views ∧
  (∃ xs, Body.ColumnWire l.child (l.column body) xs ∧ out.children = xs.map Stream.int32Slot) ∧
  out.rows = out.views.map (logical out.children)

end Silmaril.Formats.Feather.V2.LargeListViewInt32
