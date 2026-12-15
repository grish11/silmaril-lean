module

public import Silmaril.Formats.Arrow.ListInt32.Stream.Defs
import all Silmaril.Formats.Arrow.Metadata.Defs

/-! Opt-in one-field IPC V5 FixedSizeList reader. Only a nullable
parent and one nullable signed Int32 child are admitted. -/

namespace Silmaril.Formats.Feather.V2.FixedSizeListInt32

open Arrow hiding Field
open Arrow.ListInt32 hiding Field

public structure Field where
  name : String
  childName : String
  listSize : Nat
  deriving DecidableEq, Repr

private def nested (s : KBytes) (pos : Nat) : Except Error Field := do
  let t ← table s pos
  tableShape t 7
  let name ← string s t 0
  let nullable ← bool s t 1
  let tag ← scalar s t 2 1
  if tag ≠ 16 then throw (.unsupported (.fieldType tag))
  if !nullable then throw (.unsupported .nested)
  let ty ← table s (← require (← reference s t 3))
  tableShape ty 1
  let width ← scalar s ty 0 4
  noTable s t 4 .dictionary
  let (first, count) ← vector s t 5 4 4
  if count ≠ 1 then throw (.unsupported .nested)
  let child ← field s (← target s first)
  if !child.nullable || child.type != .int32 then throw (.unsupported .nested)
  emptyVector s t 6 4 4 .customMetadata
  return ⟨name, child.name, width⟩

/-- Decode the default zero and explicit words identically. Reject the
negative half of the signed 32-bit domain before admitting the field. -/
public def readSchema (limits : Limits) (s : KBytes) : Except Error Field := do
  let (tag, payload, length) ← messageParts limits s
  if tag ≠ 1 then throw (.unsupported (.messageKind tag))
  if length ≠ 0 then throw (.malformed .bodyLength)
  let (_, fields) ← schemaWith { limits with fields := min 1 limits.fields } s payload
    (fun endian => if endian = 0 then .ok () else .error (.unsupported (.endianness endian)))
    (nested s)
  let [f] := fields | throw (.unsupported .nested)
  if f.listSize < 2^31 then return f else throw (.malformed .flatbuffer)

@[expose] public section

structure Layout where
  parent : FieldNode
  child : FieldNode
  parentValidity : Buffer
  childValidity : Buffer
  childValues : Buffer
  deriving DecidableEq, Repr

def Layout.buffers (l : Layout) : List Buffer :=
  [l.parentValidity, l.childValidity, l.childValues]

def Layout.childBuffers (l : Layout) (body : KBytes) : Body.ColumnBuffers :=
  .int32 (Body.sliceBuffer body l.childValidity) (Body.sliceBuffer body l.childValues)

def layoutOf (m : RecordBatch) : Except Stream.BatchError Layout :=
  match m.nodes, m.buffers with
  | [p, c], [pb, cb, data] =>
    if p.length = m.rowCount then .ok ⟨p, c, pb, cb, data⟩ else .error .layout
  | _, _ => .error .layout

/-- Internal slot selection after checking the product against the
complete child column. Zero width needs no division. -/
def select (width : Nat) (bits : KBytes) (xs : Array (Option Int32)) (i : Nat) :
    Except Stream.BatchError Stream.Row :=
  match Body.validAt bits i with
  | none => .error .parentValidity
  | some valid => .ok (if valid then some (xs.extract (i * width) ((i + 1) * width)).toList else none)

def readRows (width : Nat) (l : Layout) (body : KBytes) :
    Except Stream.BatchError (List Stream.Row) := do
  if ¬ (width < 2^31 ∧ l.child.length = l.parent.length * width ∧ BuffersFit body.len 0 l.buffers) then
    throw .layout
  let bits := Body.sliceBuffer body l.parentValidity
  if ¬ Body.BitmapExtent bits l.parent.length then throw .parentValidity
  let physical ← (Body.readColumn l.child (l.childBuffers body)).mapError .child
  let xs := (physical.map Stream.int32Slot).toArray
  let rows ← (List.range l.parent.length).mapM (select width bits xs)
  if rows.countP Option.isNone ≠ l.parent.nullCount then throw .parentValidity
  return rows

/-- Visit one modern envelope. Charge all declared slots against the
running budgets before decoding even the masked child words. -/
def readRecord (limits : Stream.Limits) (f : Field) (input : KBytes) (parents children offset : Nat) :
    Except Stream.BatchError Stream.Batch := do
  if !input.wf then throw (.envelope (.malformed .source))
  let env ← (readEnvelope limits.ipc input offset).mapError .envelope
  let .metadata size := env | throw .expectedRecord
  let msg ← (readMessage { limits.ipc with fields := min 2 limits.ipc.fields }
    (input.slice (offset + 8) size)).mapError .metadata
  let .recordBatch m := msg.header | throw .expectedRecord
  let l ← layoutOf m
  if limits.totalRows < parents + m.rowCount then throw .rowLimit
  if limits.totalChildren < children + l.child.length then throw .childLimit
  let body ← (readBody limits.ipc input (offset + 8 + size) msg.bodyLength).mapError .body
  let rows ← readRows f.listSize l body
  return ⟨offset, size, msg.bodyLength, l.child.length, rows⟩

end
end Silmaril.Formats.Feather.V2.FixedSizeListInt32
