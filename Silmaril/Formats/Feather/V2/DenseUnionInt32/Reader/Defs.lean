module

public import Silmaril.Formats.Arrow.ListInt32.Stream.Defs
import all Silmaril.Formats.Arrow.Metadata.Defs

/-! Opt-in, little-endian IPC V5 Dense Union with two nullable signed
Int32 children. No file, compression or default dispatch. -/

namespace Silmaril.Formats.Feather.V2.DenseUnionInt32

open Arrow hiding Field Row readRows
open Arrow.ListInt32 hiding Field

public structure Field where
  name : String
  leftName : String
  rightName : String
  leftId : Nat
  rightId : Nat
  deriving DecidableEq, Repr

/-- Schema words and signed selector bytes represent the same nonnegative codes. -/
@[expose] public def Field.Valid (f : Field) : Prop :=
  f.leftId < 128 ∧ f.rightId < 128 ∧ f.leftId ≠ f.rightId

public instance (f : Field) : Decidable f.Valid := by unfold Field.Valid; infer_instance

private def nested (s : KBytes) (pos : Nat) : Except Error Field := do
  let t ← table s pos
  tableShape t 7
  let name ← string s t 0
  let optional ← bool s t 1
  let kind ← scalar s t 2 1
  if kind ≠ 14 then throw (.unsupported (.fieldType kind))
  if !optional then throw (.unsupported .nested)
  let ty ← table s (← require (← reference s t 3))
  noTable s t 4 .dictionary
  let (pair, count) ← vector s t 5 4 4
  if count ≠ 2 then throw (.unsupported .nested)
  emptyVector s t 6 4 4 .customMetadata
  tableShape ty 2
  if (← scalar s ty 0 2) ≠ 1 then throw (.unsupported .nested)
  let (ids, n) ← vector s ty 1 4 4
  if n ≠ 2 then throw (.unsupported .nested)
  let a ← uint s ids 4
  let b ← uint s (ids + 4) 4
  let l ← field s (← target s pair)
  let r ← field s (← target s (pair + 4))
  if !l.nullable || !r.nullable || l.type != .int32 || r.type != .int32 then throw (.unsupported .nested)
  let f : Field := ⟨name, l.name, r.name, a, b⟩
  if ¬ f.Valid then throw (.unsupported .nested)
  return f

/-- Require Dense mode, two explicit IDs and all three schema nullable flags. -/
public def readSchema (limits : Limits) (s : KBytes) : Except Error Field := do
  let (tag, payload, length) ← messageParts limits s
  if tag ≠ 1 then throw (.unsupported (.messageKind tag))
  if length ≠ 0 then throw (.malformed .bodyLength)
  let (_, fields) ← schemaWith { limits with fields := min 1 limits.fields } s payload
    (fun endian => if endian = 0 then .ok () else .error (.unsupported (.endianness endian)))
    (nested s)
  let [f] := fields | throw (.unsupported .nested)
  return f

@[expose] public section

inductive Arm where
  | left
  | right
  deriving DecidableEq, Repr

def Field.code (f : Field) : Arm → Nat
  | .left => f.leftId
  | .right => f.rightId

structure Row where
  arm : Arm
  offset : Nat
  value : Option Int32
  deriving DecidableEq, Repr

/-- Compare consecutive selections of each arm separately. Equal offsets
and gaps are permitted. -/
def Ordered (rows : List Row) : Prop :=
  let indices := fun a => (rows.filter (fun r => r.arm == a)).map Row.offset
  (indices .left).IsChain (· ≤ ·) ∧ (indices .right).IsChain (· ≤ ·)

instance (rows : List Row) : Decidable (Ordered rows) := by unfold Ordered; infer_instance

structure Layout where
  parent : FieldNode
  left : FieldNode
  right : FieldNode
  ids : Buffer
  offsets : Buffer
  leftBits : Buffer
  leftData : Buffer
  rightBits : Buffer
  rightData : Buffer
  deriving DecidableEq, Repr

def Layout.buffers (l : Layout) : List Buffer :=
  [l.ids, l.offsets, l.leftBits, l.leftData, l.rightBits, l.rightData]

def Layout.childCount (l : Layout) : Nat := l.left.length + l.right.length

def layoutOf (m : RecordBatch) : Except Stream.BatchError Layout :=
  match m.nodes, m.buffers with
  | [p, l, r], [ids, offsets, lb, ld, rb, rd] =>
    if p.length = m.rowCount then .ok ⟨p,l,r,ids,offsets,lb,ld,rb,rd⟩ else .error .layout
  | _, _ => .error .layout

def Layout.child (l : Layout) (body : KBytes) : Arm → Body.ColumnBuffers
  | .left => .int32 (Body.sliceBuffer body l.leftBits) (Body.sliceBuffer body l.leftData)
  | .right => .int32 (Body.sliceBuffer body l.rightBits) (Body.sliceBuffer body l.rightData)

/-- V5 has no parent bitmap. The bounded profile uses exact selector
and offset lengths. Child payloads may have trailing bytes. -/
def Layout.Fits (l : Layout) (body : KBytes) : Prop :=
  BuffersFit body.len 0 l.buffers ∧ l.parent.nullCount = 0 ∧
    l.ids.length = l.parent.length ∧ l.offsets.length = 4 * l.parent.length

instance (l : Layout) (body : KBytes) : Decidable (l.Fits body) := by
  unfold Layout.Fits
  infer_instance

def select (f : Field) (ids offsets : KBytes) (xs ys : Array (Option Int32)) (i : Nat) :
    Except Stream.BatchError Row := do
  let some code := ids.readLE i 1 | throw .layout
  let some j := Body.offsetAt offsets i | throw .offsets
  if code = f.leftId then
    let some x := xs[j]? | throw .offsets
    return ⟨.left, j, x⟩
  else if code = f.rightId then
    let some y := ys[j]? | throw .offsets
    return ⟨.right, j, y⟩
  else throw .layout

def readRows (f : Field) (l : Layout) (body : KBytes) : Except Stream.BatchError (List Row) := do
  if ¬ (f.Valid ∧ l.Fits body) then throw .layout
  let xs ← (Body.readColumn l.left (l.child body .left)).mapError .child
  let ys ← (Body.readColumn l.right (l.child body .right)).mapError .child
  let rows ← (List.range l.parent.length).mapM
    (select f (Body.sliceBuffer body l.ids) (Body.sliceBuffer body l.offsets)
      (xs.map Stream.int32Slot).toArray (ys.map Stream.int32Slot).toArray)
  if ¬ Ordered rows then throw .offsets
  return rows

structure Batch where
  field : Field
  offset : Nat
  metadataSize : Nat
  bodyLength : Nat
  childCount : Nat
  rows : List Row
  deriving DecidableEq, Repr

/-- Charge both complete arms, including unselected and masked slots. -/
def readRecord (limits : Stream.Limits) (f : Field) (input : KBytes) (parents children offset : Nat) :
    Except Stream.BatchError Batch := do
  if !input.wf then throw (.envelope (.malformed .source))
  let env ← (readEnvelope limits.ipc input offset).mapError .envelope
  let .metadata size := env | throw .expectedRecord
  let msg ← (readMessage { limits.ipc with fields := min 3 limits.ipc.fields }
    (input.slice (offset + 8) size)).mapError .metadata
  let .recordBatch m := msg.header | throw .expectedRecord
  let l ← layoutOf m
  if limits.totalRows < parents + m.rowCount then throw .rowLimit
  if limits.totalChildren < children + l.childCount then throw .childLimit
  let body ← (readBody limits.ipc input (offset + 8 + size) msg.bodyLength).mapError .body
  let rows ← readRows f l body
  return ⟨f, offset, size, msg.bodyLength, l.childCount, rows⟩

end
end Silmaril.Formats.Feather.V2.DenseUnionInt32
