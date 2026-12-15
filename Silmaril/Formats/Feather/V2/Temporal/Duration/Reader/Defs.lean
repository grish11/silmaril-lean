module

public import Silmaril.Formats.Arrow.Body.Defs
import all Silmaril.Formats.Arrow.Metadata.Defs

/-! Opt-in IPC V5 record with one nullable
[Duration](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Schema.fbs#L439-L468)
field. The unit describes elapsed time. There is no epoch, timezone,
day boundary or rescaling. -/

namespace Silmaril.Formats.Feather.V2.Temporal.Duration

open Arrow

@[expose] public section

abbrev TimeUnit := SchemaReader.TimestampUnit

/-- The enum is shared with Timestamp, but omission means MILLISECOND. -/
def normalize (unit : Option Nat) : Except Arrow.Error TimeUnit :=
  SchemaReader.TimestampUnit.normalize (some (unit.getD 1))

/-- The nullable Duration field has IPC union tag 18. -/
structure Field where
  name : String
  unit : TimeUnit
  deriving DecidableEq, Repr

end

private def readType (s : KBytes) (tag : Nat) (t : Table) : Except Arrow.Error TimeUnit := do
  if tag ≠ 18 then throw (.unsupported (.fieldType tag))
  tableShape t 1
  let unit ← (← slot s t 0 2).mapM fun pos => uint s pos 2
  normalize unit

private def readField (limits : Limits) (s : KBytes) (t : Table) : Except Arrow.Error Field := do
  let (_, first, count) ← schemaFields limits s t
    (fun endian => if endian = 0 then .ok () else .error (.unsupported (.endianness endian)))
    (fun () => emptyVector s t 3 8 8 .schemaFeatures)
  if count ≠ 1 then throw (.malformed .batchLayout)
  let (nullable, field) ← fieldWith s (← target s first) (readType s)
    (fun name nullable unit => (nullable, Field.mk name unit))
  if !nullable then throw (.unsupported (.fieldType 18))
  return field

/-- Standalone bodyless Schema Message. Reuse the native IPC table,
field, metadata and reference checks without changing SchemaReader. -/
public def readSchema (limits : Limits) (s : KBytes) : Except Arrow.Error Field := do
  let (tag, payload, len) ← messageParts limits s
  if tag ≠ 1 then throw (.unsupported (.messageKind tag))
  if len ≠ 0 then throw (.malformed .bodyLength)
  readField limits s payload

@[expose] public section

abbrev Counts := List (Option Int64)

structure Result where
  field : Field
  ticks : Counts
  deriving DecidableEq, Repr

/-- The eight-byte little-endian word is required even at a null position. -/
def readSlot (bitmap data : KBytes) (i : Nat) : Except Arrow.Error (Option Int64) := do
  let some valid := Body.validAt bitmap i | throw (.malformed .validityBitmap)
  let some word := data.readLE (8 * i) 8 | throw (.malformed .bodyValues)
  return if valid then some (Int64.ofNat word) else none

/-- A single fixed-width column at the original descriptor offsets. -/
def readBody (limits : Limits) (batch : RecordBatch) (body : KBytes) :
    Except Arrow.Error Counts := do
  if body.len > limits.bodyBytes then throw (.limit .bodyBytes)
  if batch.rowCount > limits.rows then throw (.limit .rows)
  if !body.wf then throw (.malformed .source)
  if body.len % 8 ≠ 0 then throw (.malformed .alignment)
  let [node] := batch.nodes | throw (.malformed .batchLayout)
  let [bm, data] := batch.buffers | throw (.malformed .batchLayout)
  if node.length ≠ batch.rowCount ∨ ¬ BuffersFit body.len 0 [bm, data] then
    throw (.malformed .batchLayout)
  if bm.length ≠ 0 ∧ 8 * bm.length < node.length then throw (.malformed .validityBitmap)
  if 8 * node.length > data.length then throw (.malformed .bodyValues)
  let xs ← (List.range node.length).mapM (readSlot (Body.sliceBuffer body bm) (Body.sliceBuffer body data))
  if xs.countP Option.isNone ≠ node.nullCount then throw (.malformed .validityBitmap)
  return xs

/-- Delimited Schema and uncompressed RecordBatch metadata and exact
body. The caller supplies the number of rows already charged. -/
def readRecord (limits : ObservationLimits) (sch msg body : KBytes) (prior : Nat) :
    Except Arrow.Error Result := do
  let field ← readSchema limits.ipc sch
  let m ← Arrow.readMessage limits.ipc msg
  let .recordBatch batch := m.header | throw (.malformed .batchLayout)
  if m.bodyLength ≠ body.len then throw (.malformed .bodyLength)
  Body.checkBudget limits 1 (prior + batch.rowCount)
  return ⟨field, ← readBody limits.ipc batch body⟩

end
end Silmaril.Formats.Feather.V2.Temporal.Duration
