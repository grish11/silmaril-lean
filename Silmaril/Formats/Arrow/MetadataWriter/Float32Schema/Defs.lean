module

public import Silmaril.Formats.Arrow.StreamWriter.Defs
import all Silmaril.Formats.Arrow.Metadata.Defs

/-! Opt-in little-endian V5 FloatingPoint SINGLE. The physical record
carrier uses integer bit reinterpretation and never evaluates a float. -/

public section

namespace Silmaril.Formats.Arrow.MetadataWriter.Float32Schema

structure Declaration where
  name : String
  nullable : Bool
  deriving DecidableEq, Repr

private def single (bytes : KBytes) (tag : Nat) (payload : Table) : Except Error Unit := do
  if tag ≠ 3 then throw (.unsupported (.fieldType tag))
  tableShape payload 1
  if (← scalar bytes payload 0 2) ≠ 1 then throw (.unsupported (.fieldType tag))

/-- Check the V5 message, endianness, each type union and its short
precision. Omitted precision defaults to HALF and is refused. -/
def readMetadata (limits : Limits) (bytes : KBytes) : Except Error (List Declaration) :=
  readMixedSchema limits bytes fun payload => do
    let (endian, fields) ← schemaWith limits bytes payload readSchemaEndianness
      (fun pos => fieldWith bytes pos (single bytes) fun name nullable _ => Declaration.mk name nullable)
    if endian ≠ .little then throw (.unsupported (.endianness endian.code))
    return fields

@[expose] section

open Wire (words halfwords messagePrefix fieldFragment schemaPayloadOf)

/-- One vtable entry at offset four points to the SINGLE short (1). -/
def fragment (f : Declaration) : KBytes :=
  fieldFragment f.name f.nullable 3 (words [halfwords 6 8, 4, 8, 1, 0])

def metadata (fs : List Declaration) : KBytes :=
  messagePrefix 1 56 0 ++ schemaPayloadOf (fs.map fragment)

def schemaSize (fs : List Declaration) : Nat :=
  let endVector := 20 + fs.length * 4
  48 + (endVector + Writer.padding endVector) +
    (fs.map fun f => let n := 53 + f.name.utf8ByteSize; n + Writer.padding n).sum

def header (fs : List Declaration) : KBytes :=
  StreamWriter.envelopeBytes (schemaSize fs) ++ metadata fs

def readSchema (limits : Limits) (input : KBytes) : Except Error (List Declaration × Nat) := do
  if !input.wf then throw (.malformed .source)
  let .metadata size ← readEnvelope limits input 0 | throw (.malformed .schemaOrder)
  let fs ← readMetadata limits (input.slice 8 size)
  return (fs, 8 + size)

def emitSchema (limits : Limits) (fs : List Declaration) : Except Error KBytes := do
  if fs.length > limits.fields then throw (.limit .fields)
  if schemaSize fs ≥ 2^31 then throw (.malformed .metadataLength)
  if schemaSize fs > limits.metadataBytes then throw (.limit .metadataBytes)
  let bytes := header fs
  if (← readSchema limits bytes) = (fs, 8 + schemaSize fs) then return bytes
  else throw (.malformed .flatbuffer)

structure SchemaBounds (l : Limits) (fs : List Declaration) : Prop where
  fields : fs.length ≤ l.fields
  signed : schemaSize fs < 2^31
  budget : schemaSize fs ≤ l.metadataBytes

/-- The carrier cannot be selected by parsing an Int, HALF or DOUBLE schema. -/
structure Binding (l : Limits) (input : KBytes) where
  fields : List Declaration
  next : Nat
  checked : readSchema l input = .ok (fields, next)

def bindSchema (l : Limits) (input : KBytes) : Except Error (Binding l input) :=
  match h : readSchema l input with
  | .error e => .error e
  | .ok (fs, next) => .ok ⟨fs, next, h⟩

abbrev Slot := Option UInt32

structure Words where
  field : Declaration
  slots : List Slot
  deriving DecidableEq, Repr

/-- This is a physical layout key for records only. It is never serialized
as the stream's schema. RecordBatch metadata carries no scalar type tag. -/
def carrier (f : Declaration) : Arrow.Field := ⟨f.name, f.nullable, .int32⟩

def Words.column (c : Words) : Writer.NamedColumn :=
  ⟨c.field.name, c.field.nullable, .int32 (c.slots.map (Option.map UInt32.toInt32))⟩

def batch (rows : Nat) (cs : List Words) : Writer.BatchInput :=
  ⟨rows, cs.map Words.column⟩

def observe (rows : Nat) (cs : List Words) : List (List Slot) :=
  (cs.map Words.slots).foldr (List.zipWith List.cons) (List.replicate rows [])

def recover : Option Value → Except Error Slot
  | none => .ok none
  | some (.int32 bits) => .ok (some bits.toUInt32)
  | some (.utf8 _) => .error (.malformed .bodyValues)

/-- Recover raw words only under a checked SINGLE binding. -/
def decode {input : KBytes} (l : ObservationLimits) (b : Binding l.ipc input)
    (f : BatchFrame (b.fields.map carrier)) : Except Error (List (List Slot)) := do
  let rows ← decodeBatch l f
  rows.mapM (List.mapM recover)

def emitRecord {input : KBytes} (l : ObservationLimits) (b : Binding l.ipc input)
    (rows : Nat) (cs : List Words) : Except Error KBytes :=
  StreamWriter.emitRecord l (b.fields.map carrier) (batch rows cs)

/-- Materialized validity bits and one little-endian word per slot.
The placeholder at a null slot is zero. -/
def Words.parts (c : Words) : List KBytes :=
  [Writer.emitBitmap c.slots, Writer.emitWords 4 (c.slots.map fun x => (x.getD 0).toNat)]

def Words.node (c : Words) : FieldNode := ⟨c.slots.length, c.slots.countP Option.isNone⟩

def packed (cs : List Words) := Writer.packBuffers 0 (cs.flatMap Words.parts)

def record (rows : Nat) (cs : List Words) : Message :=
  ⟨.recordBatch ⟨rows, cs.map Words.node, (packed cs).1⟩, (packed cs).2.len⟩

def frame (rows : Nat) (cs : List Words) : KBytes :=
  let md := MetadataWriter.encode (record rows cs)
  StreamWriter.envelopeBytes md.len ++ (md ++ (packed cs).2)

def extent (rows : Nat) : Nat :=
  let v := (rows + 7) / 8
  v + Writer.padding v + (4 * rows + Writer.padding (4 * rows))

def Shape (rows : Nat) (cs : List Words) : Prop :=
  ∀ c ∈ cs, c.slots.length = rows ∧ (c.field.nullable = false → ∀ x ∈ c.slots, x.isSome)

structure RecordBounds (l : ObservationLimits) (width rows : Nat) : Prop where
  fields : width ≤ l.ipc.fields
  rowsCap : rows ≤ l.ipc.rows
  signedRows : rows < 2^63
  totalRows : rows ≤ l.totalRows
  cells : width * rows ≤ l.totalCells
  metadata : 104 + 48 * width ≤ l.ipc.metadataBytes
  signedMetadata : 104 + 48 * width < 2^31
  body : width * extent rows ≤ l.ipc.bodyBytes
  signedBody : width * extent rows < 2^63

end

end Silmaril.Formats.Arrow.MetadataWriter.Float32Schema
