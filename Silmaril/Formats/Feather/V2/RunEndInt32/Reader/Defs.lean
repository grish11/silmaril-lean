module

public import Silmaril.Formats.Arrow.ListInt32.Stream.Defs
import all Silmaril.Formats.Arrow.Metadata.Defs

/-! Opt-in, little-endian IPC V5 run-end encoding with signed Int32
ends and nullable Int32 values. One unsliced uncompressed record. -/

namespace Silmaril.Formats.Feather.V2.RunEndInt32

open Arrow hiding Field Row readRows
open Arrow.ListInt32 hiding Field

public structure Field where
  name : String
  deriving DecidableEq, Repr

private def nested (s : KBytes) (pos : Nat) : Except Error Field := do
  let t ← table s pos
  tableShape t 7
  let name ← string s t 0
  let optional ← bool s t 1
  let kind ← scalar s t 2 1
  if kind ≠ 22 then throw (.unsupported (.fieldType kind))
  if !optional then throw (.unsupported .nested)
  let ty ← table s (← require (← reference s t 3))
  noTable s t 4 .dictionary
  let (pair, count) ← vector s t 5 4 4
  if count ≠ 2 then throw (.unsupported .nested)
  emptyVector s t 6 4 4 .customMetadata
  tableShape ty 0
  let ends ← field s (← target s pair)
  let values ← field s (← target s (pair + 4))
  if ends ≠ ⟨"run_ends", false, .int32⟩ then throw (.unsupported .nested)
  if values ≠ ⟨"values", true, .int32⟩ then throw (.unsupported .nested)
  return ⟨name⟩

/-- Require the standard child names, roles, types and nullable flags. -/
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

structure Run where
  stop : Int32
  value : Option Int32
  deriving DecidableEq, Repr

/-- Exclusive end. Nonpositive signed words map to zero and fail the
strict increase check, including at the first run. -/
def Run.endIndex (r : Run) : Nat := r.stop.toInt.toNat

structure Decoded where
  runs : List Run
  rows : List (Option Int32)
  deriving DecidableEq, Repr

structure Layout where
  parent : FieldNode
  ends : FieldNode
  values : FieldNode
  endBits : Buffer
  endData : Buffer
  valueBits : Buffer
  valueData : Buffer
  deriving DecidableEq, Repr

def Layout.buffers (l : Layout) : List Buffer :=
  [l.endBits, l.endData, l.valueBits, l.valueData]

def Layout.childCount (l : Layout) : Nat := l.ends.length + l.values.length

def layoutOf (m : RecordBatch) : Except Stream.BatchError Layout :=
  match m.nodes, m.buffers with
  | [p, e, v], [eb, ed, vb, vd] =>
    if p.length = m.rowCount then .ok ⟨p,e,v,eb,ed,vb,vd⟩ else .error .layout
  | _, _ => .error .layout

def Layout.endColumn (l : Layout) (body : KBytes) : Body.ColumnBuffers :=
  .int32 (Body.sliceBuffer body l.endBits) (Body.sliceBuffer body l.endData)

def Layout.valueColumn (l : Layout) (body : KBytes) : Body.ColumnBuffers :=
  .int32 (Body.sliceBuffer body l.valueBits) (Body.sliceBuffer body l.valueData)

/-- Each run spans at least one row. The final end of an unsliced
nonempty array must fit a positive signed Int32. -/
def Layout.Fits (l : Layout) (body : KBytes) : Prop :=
  BuffersFit body.len 0 l.buffers ∧ l.parent.nullCount = 0 ∧ l.ends.nullCount = 0 ∧
    l.ends.length = l.values.length ∧ l.ends.length ≤ l.parent.length ∧ l.parent.length < 2^31

instance (l : Layout) (body : KBytes) : Decidable (l.Fits body) := by
  unfold Layout.Fits
  infer_instance

private def runAt (xs ys : Array (Option Int32)) (i : Nat) : Except Stream.BatchError Run := do
  let some (some stop) := xs[i]? | throw .layout
  let some v := ys[i]? | throw .layout
  return ⟨stop, v⟩

/-- Check the entire sequence before allocating any expanded rows. -/
private def validEnds (length prev : Nat) : List Run → Bool
  | [] => prev == length
  | r :: rs => prev < r.endIndex && r.endIndex ≤ length && validEnds length r.endIndex rs

private def expand (prev : Nat) (acc : List (Option Int32)) : List Run → List (Option Int32)
  | [] => acc.reverse
  | r :: rs => expand r.endIndex (List.replicate (r.endIndex - prev) r.value ++ acc) rs

private def readRuns (l : Layout) (body : KBytes) : Except Stream.BatchError (List Run) := do
  if ¬ l.Fits body then throw .layout
  let xs ← (Body.readColumn l.ends (l.endColumn body)).mapError .child
  let ys ← (Body.readColumn l.values (l.valueColumn body)).mapError .child
  (List.range l.ends.length).mapM
    (runAt (xs.map Stream.int32Slot).toArray (ys.map Stream.int32Slot).toArray)

private def readRows (l : Layout) (body : KBytes) : Except Stream.BatchError Decoded := do
  let runs ← readRuns l body
  if !validEnds l.parent.length 0 runs then throw .layout
  return ⟨runs, expand 0 [] runs⟩

structure Batch where
  field : Field
  offset : Nat
  metadataSize : Nat
  bodyLength : Nat
  childCount : Nat
  decoded : Decoded
  deriving DecidableEq, Repr

end

/-- Bound logical expansion by the remaining row budget independently of
the two full physical arrays. Check both budgets before visiting the body. -/
public def readRecord (limits : Stream.Limits) (f : Field) (input : KBytes) (parents children offset : Nat) :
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
  let decoded ← readRows l body
  return ⟨f, offset, size, msg.bodyLength, l.childCount, decoded⟩

end Silmaril.Formats.Feather.V2.RunEndInt32
