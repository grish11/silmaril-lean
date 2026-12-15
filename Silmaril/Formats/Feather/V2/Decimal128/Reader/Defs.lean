module

public import Silmaril.Formats.Arrow.Body.Defs
import all Silmaril.Formats.Arrow.Metadata.Defs

/-! Opt-in delimited IPC V5 records with one nullable Decimal128
column. Physical readback and checking decimal precision are separate. -/

namespace Silmaril.Formats.Feather.V2.Decimal128

open Arrow

@[expose] public section

structure Parameters where
  precision : Int32
  scale : Int32
  deriving DecidableEq, Repr

structure Field where
  name : String
  params : Parameters
  deriving DecidableEq, Repr

/-- The unsigned wire words encode signed 32-bit scalars. A valid
precision has the same positive encoding. Scale has no extra bound. -/
def normalize (precision scale : Nat) (width : Option Nat) : Except Arrow.Error Parameters :=
  if width.getD 128 ≠ 128 then .error (.unsupported (.fieldType 7))
  else if 1 ≤ precision ∧ precision ≤ 38 then .ok ⟨Int32.ofNat precision, Int32.ofNat scale⟩
  else .error (.malformed .flatbuffer)

end

private def readType (s : KBytes) (tag : Nat) (t : Table) : Except Arrow.Error Parameters := do
  if tag ≠ 7 then throw (.unsupported (.fieldType tag))
  tableShape t 3
  let p ← scalar s t 0 4
  let scale ← scalar s t 1 4
  let width ← (← slot s t 2 4).mapM fun pos => uint s pos 4
  normalize p scale width

private def readField (limits : Limits) (s : KBytes) (t : Table) : Except Arrow.Error Field := do
  let (_, first, count) ← schemaFields limits s t
    (fun endian => if endian = 0 then .ok () else .error (.unsupported (.endianness endian)))
    (fun () => emptyVector s t 3 8 8 .schemaFeatures)
  if count ≠ 1 then throw (.malformed .batchLayout)
  let (nullable, field) ← fieldWith s (← target s first) (readType s)
    (fun name nullable params => (nullable, Field.mk name params))
  if !nullable then throw (.unsupported (.fieldType 7))
  return field

/-- Standalone bodyless Schema Message. Reuse the native IPC table,
field, metadata and reference checks without changing SchemaReader. -/
public def readSchema (limits : Limits) (s : KBytes) : Except Arrow.Error Field := do
  let (tag, payload, len) ← messageParts limits s
  if tag ≠ 1 then throw (.unsupported (.messageKind tag))
  if len ≠ 0 then throw (.malformed .bodyLength)
  readField limits s payload

@[expose] public section

abbrev Coefficients := List (Option Int)

structure Result where
  field : Field
  coefficients : Coefficients
  deriving DecidableEq, Repr

/-- The 16-byte little-endian word is required even at a null position. -/
def readSlot (bitmap data : KBytes) (i : Nat) : Except Arrow.Error (Option Int) := do
  let some valid := Body.validAt bitmap i | throw (.malformed .validityBitmap)
  let some word := data.readLE (16 * i) 16 | throw (.malformed .bodyValues)
  let signed := if word < 2^127 then (word : Int) else (word : Int) - 2^128
  return if valid then some signed else none

/-- A single fixed-width column at the original descriptor offsets. -/
def readBody (limits : Limits) (batch : RecordBatch) (body : KBytes) :
    Except Arrow.Error Coefficients := do
  if body.len > limits.bodyBytes then throw (.limit .bodyBytes)
  if batch.rowCount > limits.rows then throw (.limit .rows)
  if !body.wf then throw (.malformed .source)
  if body.len % 8 ≠ 0 then throw (.malformed .alignment)
  let [node] := batch.nodes | throw (.malformed .batchLayout)
  let [bm, data] := batch.buffers | throw (.malformed .batchLayout)
  if node.length ≠ batch.rowCount ∨ ¬ BuffersFit body.len 0 [bm, data] then
    throw (.malformed .batchLayout)
  if bm.length ≠ 0 ∧ 8 * bm.length < node.length then throw (.malformed .validityBitmap)
  if 16 * node.length > data.length then throw (.malformed .bodyValues)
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

inductive CheckedError where
  | physical (cause : Arrow.Error)
  | precision
  deriving DecidableEq, Repr

/-- Check only present coefficients. Schema admission bounds the exponent
by 38. Unbounded magnitude avoids overflow at the signed minimum. -/
def readChecked (limits : ObservationLimits) (sch msg body : KBytes) (prior : Nat) :
    Except CheckedError Result := do
  let r ← (readRecord limits sch msg body prior).mapError .physical
  let bound := 10 ^ r.field.params.precision.toInt.toNat
  if r.coefficients.all (fun x => x.all fun n => n.natAbs < bound) then return r
  else throw .precision

end
end Silmaril.Formats.Feather.V2.Decimal128
