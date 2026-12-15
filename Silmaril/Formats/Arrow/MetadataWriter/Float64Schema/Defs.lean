module

public import Silmaril.Formats.Arrow.StreamWriter.Defs
import all Silmaril.Formats.Arrow.Metadata.Defs

/-! Opt-in little-endian V5 FloatingPoint DOUBLE. The physical record
carrier uses integer bit reinterpretation and never evaluates a float. -/

public section

namespace Silmaril.Formats.Arrow.MetadataWriter.Float64Schema

structure Declaration where
  name : String
  nullable : Bool
  deriving DecidableEq, Repr

private def double (bytes : KBytes) (tag : Nat) (payload : Table) : Except Error Unit := do
  if tag ≠ 3 then throw (.unsupported (.fieldType tag))
  tableShape payload 1
  if (← scalar bytes payload 0 2) ≠ 2 then throw (.unsupported (.fieldType tag))

/-- Check the V5 message, endianness, each type union and its short
precision. Omitted precision defaults to HALF and is refused. -/
def readMetadata (limits : Limits) (bytes : KBytes) : Except Error (List Declaration) :=
  readMixedSchema limits bytes fun payload => do
    let (endian, fields) ← schemaWith limits bytes payload readSchemaEndianness
      (fun pos => fieldWith bytes pos (double bytes) fun name nullable _ => Declaration.mk name nullable)
    if endian ≠ .little then throw (.unsupported (.endianness endian.code))
    return fields

@[expose] section

open Wire (words halfwords messagePrefix fieldFragment schemaPayloadOf)

/-- One vtable entry at offset four points to the DOUBLE short (2). -/
def fragment (f : Declaration) : KBytes :=
  fieldFragment f.name f.nullable 3 (words [halfwords 6 8, 4, 8, 2, 0])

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

/-- The carrier cannot be selected by parsing an Int, HALF or SINGLE schema. -/
structure Binding (l : Limits) (input : KBytes) where
  fields : List Declaration
  next : Nat
  checked : readSchema l input = .ok (fields, next)

def bindSchema (l : Limits) (input : KBytes) : Except Error (Binding l input) :=
  match h : readSchema l input with
  | .error e => .error e
  | .ok (fs, next) => .ok ⟨fs, next, h⟩

end

end Silmaril.Formats.Arrow.MetadataWriter.Float64Schema
