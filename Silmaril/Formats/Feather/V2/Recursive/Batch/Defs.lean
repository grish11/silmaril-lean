module

public import Silmaril.Formats.Feather.V2.Recursive.Schema.Defs
public import Silmaril.Formats.Arrow.RecursiveSchema.Batch.Placement.Defs

/-! Structural ownership in one uncompressed signed recursive V5 batch.
The [original vectors](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Message.fbs#L86-L119)
are consumed in preorder, including descriptors of length zero. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.Recursive.Batch

open Arrow (RecordBatch FieldNode Buffer)
open Arrow.RecursiveSchema (Wire.Kind Field validArity)
open Arrow.RecursiveSchema.Batch

/-- Positions of the two original fixed-stride vectors. The native
recursive reader has a tighter descriptor cap than the flat reader. -/
def header {ipc : Arrow.Limits} {s : KBytes} {r : RecordBatch} {len : Nat}
    (w : Temporal.Metadata.BatchAt ipc s r len) : Arrow.RecursiveSchema.Wire.BatchHeader :=
  ⟨len, r.rowCount, w.nodeStart, r.nodes.length, w.bufferStart, r.buffers.length⟩

def carrier {ipc : Arrow.Limits} {s : KBytes} {r : RecordBatch} {len : Nat}
    (w : Temporal.Metadata.BatchAt ipc s r len) (body : KBytes) (cap : Nat) : Carrier :=
  ⟨s, header w, body, cap⟩

/-- Each step reads the next complete signed LE32 offset, even under a
null List. The native profile starts at zero and uses the last as child length. -/
inductive Steps (s : KBytes) : Nat → Nat → Nat → Nat → Prop where
  | done {i last} : Steps s 0 i last last
  | next {n i prev v last} : s.readLE (4 * (i + 1)) 4 = some v →
      v < 2^31 → prev ≤ v → Steps s n (i + 1) v last → Steps s (n + 1) i prev last

def Offsets (s : KBytes) (length last : Nat) : Prop :=
  s.readLE 0 4 = some 0 ∧ Steps s length 0 0 last

structure Region (r : RecordBatch) (body : KBytes) (atCursor : Cursor) (b : Buffer) : Prop where
  ordinal : r.buffers[atCursor.bufferIndex]? = some b
  fits : b.Fits body.len atCursor.previousEnd

/-- The node's own payload after its validity descriptor. Struct has
no further descriptor. Signed leaf extents are exact in this reader. -/
inductive Own (r : RecordBatch) (body : KBytes) (c : Cursor) (rows : Nat) :
    Wire.Kind → Option Buffer → Nat → Cursor → Prop where
  | struct : Own r body c rows .struct none rows c
  | values {k b} : (k = .int32 ∨ k = .int64) → Region r body c b →
      b.length = payloadBytes k rows → Own r body c rows k (some b) rows (c.afterBuffer b)
  | list {b last} : Region r body c b → 4 * (rows + 1) ≤ b.length →
      Offsets (Arrow.Body.sliceBuffer body b) rows last →
      Own r body c rows .list (some b) last (c.afterBuffer b)

/-- The child forest consumes its complete part of both vectors before
the next sibling. Struct propagates its length to every child. Slot
accounting uses node lengths without consulting the validity bits. -/
inductive Forest (r : RecordBatch) (body : KBytes) (cap : Nat) :
    Nat → Nat → List Field → Cursor → List FieldLayout → Cursor → Prop where
  | nil {d rows c} : Forest r body cap d rows [] c [] c
  | cons {d rows name nullable k children siblings c n v p childRows childStart kids middle rest stop} :
      validArity k children.length = true →
      r.nodes[c.nodeIndex]? = some n → n.length = rows → n.nullCount ≤ n.length →
      c.slots + n.length ≤ cap →
      Region r body (c.afterNode n) v → ValidityExtent n v →
      Own r body ((c.afterNode n).afterBuffer v) n.length k p childRows childStart →
      Forest r body cap d childRows children childStart kids middle →
      Forest r body cap (d + 1) rows siblings middle rest stop →
      Forest r body cap (d + 1) rows (.node name nullable k children :: siblings) c
        (.field n v p kids :: rest) stop

structure Complete (r : RecordBatch) (body : KBytes) (limits : Limits)
    (schema : Arrow.RecursiveSchema.Schema) (layouts : List FieldLayout) (stop : Cursor) : Prop where
  forest : Forest r body limits.slots limits.schema.depth r.rowCount schema.fields {} layouts stop
  nodes : stop.nodeIndex = r.nodes.length
  buffers : stop.bufferIndex = r.buffers.length

def nodes : FieldLayout → List FieldNode
  | .field n _ _ children => n :: children.flatMap nodes

def buffers (layouts : List FieldLayout) : List Buffer :=
  layouts.flatMap (FieldLayout.buffers Option.toList)

/-- Envelope, vector words and body geometry only. No partition or
successful parser is required. All metadata positions are slice-relative. -/
structure FrameAt (ipc : Arrow.Limits) (input : KBytes) (off size : Nat) (r : RecordBatch) (len : Nat) where
  source : input.wf = true
  envelope : Arrow.EnvelopeWire ipc input.toList off (.metadata size)
  metadata : Temporal.Metadata.BatchAt ipc (input.slice (off + 8) size) r len
  descriptors : r.buffers.length ≤ 2 * ipc.fields
  aligned : (off + 8 + size) % 8 = 0
  padded : len % 8 = 0
  budget : len ≤ ipc.bodyBytes
  inside : off + 8 + size + len ≤ input.len

/-- Padded body on the original carrier. -/
def bodySlice (input : KBytes) (off size len : Nat) : KBytes :=
  input.slice (off + 8 + size) len

end Silmaril.Formats.Feather.V2.Recursive.Batch
