module

public import Silmaril.Formats.Arrow.ListInt32.Stream.Defs
import all Silmaril.Formats.Arrow.Metadata.Defs

/-! Opt-in uncompressed IPC V5 record for a nullable Map of required signed
Int32 keys to nullable signed Int32 values. No file or default dispatch. -/

namespace Silmaril.Formats.Feather.V2.MapInt32

open Arrow hiding Field Row readRows
open Arrow.ListInt32 hiding Field

public structure Field where
  name : String
  entriesName : String
  keyName : String
  valueName : String
  keysSorted : Bool
  deriving DecidableEq, Repr

private def branch (s : KBytes) (pos tag : Nat) (nullable : Bool) (arity : Nat) :
    Except Error (String × Arrow.Table × Nat) := do
  let t ← table s pos
  tableShape t 7
  let name ← string s t 0
  let optional ← bool s t 1
  let kind ← scalar s t 2 1
  if kind ≠ tag then throw (.unsupported (.fieldType kind))
  if optional ≠ nullable then throw (.unsupported .nested)
  let ty ← table s (← require (← reference s t 3))
  noTable s t 4 .dictionary
  let (first, count) ← vector s t 5 4 4
  if count ≠ arity then throw (.unsupported .nested)
  emptyVector s t 6 4 4 .customMetadata
  return (name, ty, first)

private def nested (s : KBytes) (pos : Nat) : Except Error Field := do
  let (name, ty, first) ← branch s pos 17 true 1
  tableShape ty 1
  let sorted ← bool s ty 0
  let (entries, st, pair) ← branch s (← target s first) 13 false 2
  tableShape st 0
  let k ← field s (← target s pair)
  let v ← field s (← target s (pair + 4))
  if k.nullable || !v.nullable || k.type != .int32 || v.type != .int32 then throw (.unsupported .nested)
  return ⟨name, entries, k.name, v.name, sorted⟩

/-- Retain all names and the keysSorted declaration. Key uniqueness and
the truth of a sorting declaration are outside the physical reader. -/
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

abbrev Entry := Int32 × Option Int32
abbrev Row := Option (List Entry)

structure Layout where
  parent : FieldNode
  entries : FieldNode
  key : FieldNode
  value : FieldNode
  parentBits : Buffer
  offsets : Buffer
  entryBits : Buffer
  keyBits : Buffer
  keyData : Buffer
  valueBits : Buffer
  valueData : Buffer
  deriving DecidableEq, Repr

def Layout.buffers (l : Layout) : List Buffer :=
  [l.parentBits, l.offsets, l.entryBits, l.keyBits, l.keyData, l.valueBits, l.valueData]

def layoutOf (m : RecordBatch) : Except Stream.BatchError Layout :=
  match m.nodes, m.buffers with
  | [p, e, k, v], [pb, off, eb, kb, kd, vb, vd] =>
    if p.length = m.rowCount then .ok ⟨p,e,k,v,pb,off,eb,kb,kd,vb,vd⟩ else .error .layout
  | _, _ => .error .layout

def Layout.keys (l : Layout) (body : KBytes) : Body.ColumnBuffers :=
  .int32 (Body.sliceBuffer body l.keyBits) (Body.sliceBuffer body l.keyData)

def Layout.values (l : Layout) (body : KBytes) : Body.ColumnBuffers :=
  .int32 (Body.sliceBuffer body l.valueBits) (Body.sliceBuffer body l.valueData)

/-- Both leaves span the full struct. Require normalized signed offsets
from zero through the entry count, including one zero for no parents. -/
def Layout.Fits (l : Layout) (body : KBytes) : Prop :=
  let n := l.entries.length
  let off := Body.sliceBuffer body l.offsets
  BuffersFit body.len 0 l.buffers ∧ l.entries.nullCount = 0 ∧ l.key.nullCount = 0 ∧
  l.key.length = n ∧ l.value.length = n ∧
  Body.BitmapExtent (Body.sliceBuffer body l.parentBits) l.parent.length ∧
  Body.BitmapExtent (Body.sliceBuffer body l.entryBits) n ∧
  Body.BitmapExtent (l.keys body).validity n ∧ Body.PayloadExtent (l.keys body) n ∧
  Body.BitmapExtent (l.values body).validity n ∧ Body.PayloadExtent (l.values body) n ∧
  off.len = 4 * (l.parent.length + 1) ∧ Body.offsetAt off 0 = some 0 ∧
  Body.offsetAt off l.parent.length = some n

instance (l : Layout) (body : KBytes) : Decidable (l.Fits body) := by
  unfold Layout.Fits
  infer_instance

/-- Check required entry and key validity even beneath a null map. -/
def readEntry (bits : KBytes) (keys values : Body.ColumnBuffers) (i : Nat) :
    Except Stream.BatchError Entry := do
  if Body.validAt bits i ≠ some true then throw .layout
  let some (.int32 k) ← (Body.readCell keys i).mapError .child | throw .layout
  let v ← (Body.readCell values i).mapError .child
  match v with
  | none => return (k, none)
  | some (.int32 x) => return (k, some x)
  | _ => throw .layout

def select (bits offsets : KBytes) (xs : Array Entry) (i : Nat) : Except Stream.BatchError Row := do
  let some lo := Body.offsetAt offsets i | throw .offsets
  let some hi := Body.offsetAt offsets (i + 1) | throw .offsets
  if ¬ (lo ≤ hi ∧ hi ≤ xs.size) then throw .offsets
  let some valid := Body.validAt bits i | throw .parentValidity
  return if valid then some (xs.extract lo hi).toList else none

def readRows (l : Layout) (body : KBytes) : Except Stream.BatchError (List Row) := do
  if ¬ l.Fits body then throw .layout
  let xs ← (List.range l.entries.length).mapM
    (readEntry (Body.sliceBuffer body l.entryBits) (l.keys body) (l.values body))
  if xs.countP (fun x => x.2.isNone) ≠ l.value.nullCount then throw .layout
  let rows ← (List.range l.parent.length).mapM
    (select (Body.sliceBuffer body l.parentBits) (Body.sliceBuffer body l.offsets) xs.toArray)
  if rows.countP Option.isNone ≠ l.parent.nullCount then throw .parentValidity
  return rows

structure Batch where
  field : Field
  offset : Nat
  metadataSize : Nat
  bodyLength : Nat
  entryCount : Nat
  rows : List Row
  deriving DecidableEq, Repr

/-- Charge one child per physical entry, which owns two complete words. -/
def readRecord (limits : Stream.Limits) (f : Field) (input : KBytes) (parents children offset : Nat) :
    Except Stream.BatchError Batch := do
  if !input.wf then throw (.envelope (.malformed .source))
  let env ← (readEnvelope limits.ipc input offset).mapError .envelope
  let .metadata size := env | throw .expectedRecord
  let msg ← (readMessage { limits.ipc with fields := min 4 limits.ipc.fields }
    (input.slice (offset + 8) size)).mapError .metadata
  let .recordBatch m := msg.header | throw .expectedRecord
  let l ← layoutOf m
  if limits.totalRows < parents + m.rowCount then throw .rowLimit
  if limits.totalChildren < children + l.entries.length then throw .childLimit
  let body ← (readBody limits.ipc input (offset + 8 + size) msg.bodyLength).mapError .body
  let rows ← readRows l body
  return ⟨f, offset, size, msg.bodyLength, l.entries.length, rows⟩

end
end Silmaril.Formats.Feather.V2.MapInt32
