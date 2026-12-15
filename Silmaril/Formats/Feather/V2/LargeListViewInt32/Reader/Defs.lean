module

public import Silmaril.Formats.Feather.V2.ListViewInt32.Reader.Defs
import all Silmaril.Formats.Feather.V2.ListViewInt32.Reader.Defs
import all Silmaril.Formats.Arrow.Metadata.Defs

/-! Opt-in, little-endian IPC V5 LargeListView with a nullable parent
and a nullable signed Int32 child. One uncompressed record. -/

namespace Silmaril.Formats.Feather.V2.LargeListViewInt32

open Arrow hiding Field Row readRows
open Arrow.ListInt32 hiding Field

public structure Field where
  name : String
  childName : String
  deriving DecidableEq, Repr

private def nested (s : KBytes) (pos : Nat) : Except Error Field := do
  let t ← table s pos
  tableShape t 7
  let name ← string s t 0
  let optional ← bool s t 1
  let kind ← scalar s t 2 1
  if kind ≠ 26 then throw (.unsupported (.fieldType kind))
  if !optional then throw (.unsupported .nested)
  let ty ← table s (← require (← reference s t 3))
  noTable s t 4 .dictionary
  let (first, count) ← vector s t 5 4 4
  if count ≠ 1 then throw (.unsupported .nested)
  emptyVector s t 6 4 4 .customMetadata
  tableShape ty 0
  let child ← field s (← target s first)
  if !child.nullable || child.type != .int32 then throw (.unsupported .nested)
  return ⟨name, child.name⟩

/-- Preserve both names. The field type and nullable flags are fixed. -/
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

open V2.ListViewInt32 (View Layout Decoded visible)

/-- Nonnegative signed LE64 slot indices and sizes. Neither word is
narrowed to a machine index before checking the child extent. -/
def wordAt (bytes : KBytes) (i : Nat) : Option Nat := do
  let word ← bytes.readLE (8 * i) 8
  if word < 2^63 then some word else none

/-- Require one word per parent in each array, allowing trailing bytes.
There is no terminal offset, including for zero rows. -/
def Geometry (l : Layout) (body : KBytes) : Prop :=
  BuffersFit body.len 0 l.buffers ∧ Body.BitmapExtent (Body.sliceBuffer body l.validity) l.parent.length ∧
    8 * l.parent.length ≤ (Body.sliceBuffer body l.offsets).len ∧
    8 * l.parent.length ≤ (Body.sliceBuffer body l.sizes).len

instance (l : Layout) (body : KBytes) : Decidable (Geometry l body) := by
  unfold Geometry
  infer_instance

/-- Check signed words even for a null parent. Nat addition cannot wrap.
No ordering or disjointness check between successive windows. -/
def readView (bits offsets sizes : KBytes) (n i : Nat) : Except Stream.BatchError View := do
  let some start := wordAt offsets i | throw .offsets
  let some size := wordAt sizes i | throw .offsets
  if start + size > n then throw .offsets
  let some valid := Body.validAt bits i | throw .parentValidity
  return ⟨valid,start,size⟩

private def readViews (l : Layout) (body : KBytes) : Except Stream.BatchError (List View) := do
  if ¬ Geometry l body then throw .layout
  let vs ← (List.range l.parent.length).mapM (readView (Body.sliceBuffer body l.validity)
    (Body.sliceBuffer body l.offsets) (Body.sliceBuffer body l.sizes) l.child.length)
  if vs.countP (fun v => !v.valid) ≠ l.parent.nullCount then throw .parentValidity
  return vs

private def readRows (available : Nat) (l : Layout) (body : KBytes) : Except Stream.BatchError Decoded := do
  let vs ← readViews l body
  if visible vs > available then throw .childLimit
  let xs ← (Body.readColumn l.child (l.column body)).mapError .child
  let children := xs.map Stream.int32Slot
  return ⟨vs, children, vs.map (ListViewInt32.select children.toArray)⟩

structure Batch where
  field : Field
  offset : Nat
  metadataSize : Nat
  bodyLength : Nat
  childCount : Nat
  decoded : Decoded
  deriving DecidableEq, Repr

end

/-- Check running parent and physical child totals before reading the body.
`available` bounds the sum of present sizes before copying any view.
Both child limits report `childLimit`. These counts do not bound peak memory. -/
public def readRecord (limits : Stream.Limits) (available : Nat) (f : Field) (input : KBytes)
    (parents children offset : Nat) :
    Except Stream.BatchError Batch := do
  if !input.wf then throw (.envelope (.malformed .source))
  let env ← (readEnvelope limits.ipc input offset).mapError .envelope
  let .metadata size := env | throw .expectedRecord
  let msg ← (readMessage { limits.ipc with fields := min 2 limits.ipc.fields }
    (input.slice (offset + 8) size)).mapError .metadata
  let .recordBatch m := msg.header | throw .expectedRecord
  let l ← ListViewInt32.layoutOf m
  if limits.totalRows < parents + m.rowCount then throw .rowLimit
  if limits.totalChildren < children + l.child.length then throw .childLimit
  let body ← (readBody limits.ipc input (offset + 8 + size) msg.bodyLength).mapError .body
  let decoded ← readRows available l body
  return ⟨f, offset, size, msg.bodyLength, l.child.length, decoded⟩

end Silmaril.Formats.Feather.V2.LargeListViewInt32
