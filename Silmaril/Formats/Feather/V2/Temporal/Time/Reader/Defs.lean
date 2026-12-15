module

public import Silmaril.Formats.Arrow.Body.Defs
import all Silmaril.Formats.Arrow.Metadata.Defs

/-! Opt-in single nullable IPC V5 Time record. The
[pinned Time table](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Schema.fbs#L256-L275)
shares the four TimeUnit codes with Timestamp. Its own defaults are
MILLISECOND and 32 bits. Values count ticks since midnight without
leap seconds. There is no date, epoch, timezone or rescaling. -/

namespace Silmaril.Formats.Feather.V2.Temporal.Time

open Arrow

@[expose] public section

abbrev TimeUnit := SchemaReader.TimestampUnit

def byteWidth : TimeUnit → Nat
  | .second | .millisecond => 4
  | .microsecond | .nanosecond => 8

def unitsPerDay : TimeUnit → Int
  | .second => 86400
  | .millisecond => 86400000
  | .microsecond => 86400000000
  | .nanosecond => 86400000000000

def normalize (unit bits : Option Nat) : Except Arrow.Error TimeUnit := do
  let u ← SchemaReader.TimestampUnit.normalize (some (unit.getD 1))
  if bits.getD 32 ≠ 8 * byteWidth u then throw (.malformed .flatbuffer)
  return u

/-- The only admitted field is nullable and has union tag 9. -/
structure Field where
  name : String
  unit : TimeUnit
  deriving DecidableEq, Repr

end

private def readType (s : KBytes) (tag : Nat) (t : Table) : Except Arrow.Error TimeUnit := do
  if tag ≠ 9 then throw (.unsupported (.fieldType tag))
  tableShape t 2
  let unit ← (← slot s t 0 2).mapM fun pos => uint s pos 2
  let bits ← (← slot s t 1 4).mapM fun pos => uint s pos 4
  normalize unit bits

private def readField (limits : Limits) (s : KBytes) (t : Table) : Except Arrow.Error Field := do
  let (_, first, count) ← schemaFields limits s t
    (fun endian => if endian = 0 then .ok () else .error (.unsupported (.endianness endian)))
    (fun () => emptyVector s t 3 8 8 .schemaFeatures)
  if count ≠ 1 then throw (.malformed .batchLayout)
  let (nullable, field) ← fieldWith s (← target s first) (readType s)
    (fun name nullable unit => (nullable, Field.mk name unit))
  if !nullable then throw (.unsupported (.fieldType 9))
  return field

/-- Standalone bodyless Schema Message. Reuse the native IPC table,
field, metadata and reference checks without changing SchemaReader. -/
public def readSchema (limits : Limits) (s : KBytes) : Except Arrow.Error Field := do
  let (tag, payload, len) ← messageParts limits s
  if tag ≠ 1 then throw (.unsupported (.messageKind tag))
  if len ≠ 0 then throw (.malformed .bodyLength)
  readField limits s payload

@[expose] public section

inductive Error where
  | ipc (cause : Arrow.Error)
  | outOfDay (slot : Nat) (ticks : Int)
  deriving DecidableEq, Repr

def signed (u : TimeUnit) (word : Nat) : Int :=
  if byteWidth u = 4 then (Int32.ofNat word).toInt else (Int64.ofNat word).toInt

abbrev InDay (u : TimeUnit) (x : Int) : Prop := 0 ≤ x ∧ x < unitsPerDay u

abbrev Counts := List (Option Int)

structure Result where
  field : Field
  ticks : Counts
  deriving DecidableEq, Repr

/-- Even a null occupies a physical word. Only present slots are
interpreted as signed counts and checked against the exclusive end. -/
def readSlot (u : TimeUnit) (bitmap data : KBytes) (i : Nat) : Except Error (Option Int) := do
  let some valid := Body.validAt bitmap i | throw (.ipc (.malformed .validityBitmap))
  let some word := data.readLE (byteWidth u * i) (byteWidth u) | throw (.ipc (.malformed .bodyValues))
  if !valid then return none
  let x := signed u word
  if InDay u x then return some x
  throw (.outOfDay i x)

/-- A single fixed-width column at the original descriptor offsets. -/
def readBody (limits : Limits) (u : TimeUnit) (batch : RecordBatch) (body : KBytes) :
    Except Error Counts := do
  if body.len > limits.bodyBytes then throw (.ipc (.limit .bodyBytes))
  if batch.rowCount > limits.rows then throw (.ipc (.limit .rows))
  if !body.wf then throw (.ipc (.malformed .source))
  if body.len % 8 ≠ 0 then throw (.ipc (.malformed .alignment))
  let [node] := batch.nodes | throw (.ipc (.malformed .batchLayout))
  let [bm, data] := batch.buffers | throw (.ipc (.malformed .batchLayout))
  if node.length ≠ batch.rowCount ∨ ¬ BuffersFit body.len 0 [bm, data] then
    throw (.ipc (.malformed .batchLayout))
  if bm.length ≠ 0 ∧ 8 * bm.length < node.length then throw (.ipc (.malformed .validityBitmap))
  if byteWidth u * node.length > data.length then throw (.ipc (.malformed .bodyValues))
  let xs ← (List.range node.length).mapM (readSlot u (Body.sliceBuffer body bm) (Body.sliceBuffer body data))
  if xs.countP Option.isNone ≠ node.nullCount then throw (.ipc (.malformed .validityBitmap))
  return xs

/-- Delimited Schema and uncompressed RecordBatch metadata and exact
body. The caller supplies the number of rows already charged. -/
def readRecord (limits : ObservationLimits) (sch msg body : KBytes) (prior : Nat) :
    Except Error Result := do
  let field ← (readSchema limits.ipc sch).mapError .ipc
  let m ← (Arrow.readMessage limits.ipc msg).mapError .ipc
  let .recordBatch batch := m.header | throw (.ipc (.malformed .batchLayout))
  if m.bodyLength ≠ body.len then throw (.ipc (.malformed .bodyLength))
  (Body.checkBudget limits 1 (prior + batch.rowCount)).mapError .ipc
  return ⟨field, ← readBody limits.ipc field.unit batch body⟩

end
end Silmaril.Formats.Feather.V2.Temporal.Time
