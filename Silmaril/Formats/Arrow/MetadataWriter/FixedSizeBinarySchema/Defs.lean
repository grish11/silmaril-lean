module

public import Silmaril.Formats.Arrow.StreamWriter.Defs
import all Silmaril.Formats.Arrow.Metadata.Defs

/-! Opt-in little-endian V5 FixedSizeBinary metadata for childless,
dictionary-free fields. The positive signed-i32 width is a profile limit. -/

public section

namespace Silmaril.Formats.Arrow.MetadataWriter.FixedSizeBinarySchema

structure Declaration where
  name : String
  nullable : Bool
  width : Nat
  deriving DecidableEq, Repr

/-- The profile takes strictly positive widths representable as a signed
FlatBuffers int. A missing byteWidth defaults to zero. -/
abbrev WidthOK (width : Nat) : Prop := 0 < width ∧ width < 2^31

private def fixed (bytes : KBytes) (tag : Nat) (payload : Table) : Except Error Nat := do
  if tag ≠ 15 then throw (.unsupported (.fieldType tag))
  tableShape payload 1
  let width ← scalar bytes payload 0 4
  if WidthOK width then return width
  else throw (.unsupported (.fieldType tag))

/-- The shared field reader also rejects dictionaries, nonempty children
and nonempty custom metadata. -/
def readMetadata (limits : Limits) (bytes : KBytes) : Except Error (List Declaration) :=
  readMixedSchema limits bytes fun payload => do
    let (endian, fields) ← schemaWith limits bytes payload readSchemaEndianness
      (fun pos => fieldWith bytes pos (fixed bytes) Declaration.mk)
    if endian ≠ .little then throw (.unsupported (.endianness endian.code))
    return fields

@[expose] section

open Wire (words halfwords messagePrefix fieldFragment schemaPayloadOf)

/-- One vtable entry at offset four points to the four-byte width. -/
def fragment (f : Declaration) : KBytes :=
  fieldFragment f.name f.nullable 15 (words [halfwords 6 8, 4, 8, f.width, 0])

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
  if ¬ ∀ f ∈ fs, WidthOK f.width then throw (.unsupported (.fieldType 15))
  let bytes := header fs
  if (← readSchema limits bytes) = (fs, 8 + schemaSize fs) then return bytes
  else throw (.malformed .flatbuffer)

structure SchemaBounds (l : Limits) (fs : List Declaration) : Prop where
  widths : ∀ f ∈ fs, WidthOK f.width
  fields : fs.length ≤ l.fields
  signed : schemaSize fs < 2^31
  budget : schemaSize fs ≤ l.metadataBytes

/-- Retain the ordered, width-bearing fields and the first continuation offset. -/
structure Binding (l : Limits) (input : KBytes) where
  fields : List Declaration
  next : Nat
  checked : readSchema l input = .ok (fields, next)

def bindSchema (l : Limits) (input : KBytes) : Except Error (Binding l input) :=
  match h : readSchema l input with
  | .error e => .error e
  | .ok (fs, next) => .ok ⟨fs, next, h⟩

end

end Silmaril.Formats.Arrow.MetadataWriter.FixedSizeBinarySchema
