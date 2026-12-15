module

public import Silmaril.Formats.Feather.V2.RunEndInt32.Reader.Defs
public import Silmaril.Formats.Feather.V2.MapInt32.Defs

/-! [RunEndEncoded](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Schema.fbs#L217-L223)
is [tag 22](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Schema.fbs#L450-L472).
The [layout](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L1095-L1128)
allows signed 16/32/64-bit ends and arbitrary value types. Here both
children are signed Int32 with the [standard roles and flags](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/cpp/src/arrow/type.cc#L1307-L1313).
The parent field is nullable. Its node counts logical rows and declares
zero nulls even when an entire run has a null value. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.RunEndInt32

open Arrow hiding Field Row
open V1.FlatBuffers Temporal
open V1 (FBTable)
open Arrow.ListInt32 hiding Field

structure FieldAt (s : KBytes) (offset : Nat) (f : Field) where
  parent : MapInt32.BranchAt s offset 22 true 2 f.name
  shape : parent.payload.slots ≤ 0
  ends : Metadata.FieldAt s parent.first ⟨"run_ends", false, .primitive .int32⟩
  values : Metadata.FieldAt s (parent.first + 4) ⟨"values", true, .primitive .int32⟩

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

/-- No parent buffers. After the parent node,
[preorder](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L1318-L1322)
visits the two child bitmap/data pairs. -/
def record (layout : Layout) : RecordBatch :=
  ⟨layout.parent.length, [layout.parent, layout.ends, layout.values], layout.buffers⟩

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

/-- The first interval begins at zero. Require an exact last end and
no leftover runs. Sliced inputs with an initial offset or an overhanging
last run are outside this profile. Adjacent equal values need not merge. -/
def EndsAt (length prev : Nat) : List Run → Prop
  | [] => prev = length
  | r :: rs => prev < r.endIndex ∧ r.endIndex ≤ length ∧ EndsAt length r.endIndex rs

/-- Expand each half-open interval in run order, including null runs. -/
def logical (prev : Nat) : List Run → List (Option Int32)
  | [] => []
  | r :: rs => List.replicate (r.endIndex - prev) r.value ++ logical r.endIndex rs

def Slot (xs ys : List (Option Int32)) (i : Nat) (r : Run) : Prop :=
  xs[i]? = some (some r.stop) ∧ ys[i]? = some r.value

/-- All words, validity bits and null counts of both original arrays,
paired by physical ordinal. This witness does not require valid ends. -/
def RunsAt (l : Layout) (body : KBytes) (runs : List Run) : Prop :=
  l.Fits body ∧ ∃ xs ys : Column,
    Body.ColumnWire l.ends (l.endColumn body) xs ∧
    Body.ColumnWire l.values (l.valueColumn body) ys ∧
    List.Forall₂ (Slot (xs.map Stream.int32Slot) (ys.map Stream.int32Slot)) (List.range l.ends.length) runs

def RowsAt (l : Layout) (body : KBytes) (out : Decoded) : Prop :=
  RunsAt l body out.runs ∧ EndsAt l.parent.length 0 out.runs ∧ out.rows = logical 0 out.runs

end Silmaril.Formats.Feather.V2.RunEndInt32
