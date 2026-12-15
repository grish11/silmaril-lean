module

public import Silmaril.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.Defs
public import Silmaril.Formats.Arrow.RecursiveSchema.Writer.Defs

/-! Direct LE V5 schema construction for one canonical Map. No record
emission. All positions are relative to the first metadata octet. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.SchemaWriter

open Arrow.MetadataWriter.Wire (words halfwords messagePrefix fieldBytes)
open Arrow.RecursiveSchema.Writer.Wire (nameFragment)

/-- Field vtable, inline object and empty type table. The optional
Map sorting bit is absent and defaults to false. -/
def branch (nameOffset nullable tag : Nat) : KBytes :=
  words [halfwords 16 20, halfwords 4 8, halfwords 9 12, halfwords 0 16,
    16, nameOffset, nullable + tag * 256, 12, 12, halfwords 4 4, 4]

/-- The parent and entries tables start at 88 and 140. Child vector
links select the signed key at 204 and value at 260. The parent's
variable-length name comes last so every reference is constant. -/
def fixed : KBytes :=
  messagePrefix 1 56 0 ++ words [halfwords 8 8, halfwords 0 4, 8, 4, 1, 20] ++
    branch (312 - 92) 1 17 ++ words [1, 140 - 120] ++
    branch (180 - 144) 0 13 ++ words [2, 204 - 172, 260 - 176] ++
    nameFragment (some "entries") ++
    fieldBytes ⟨"key", false, .int32⟩ ++ fieldBytes ⟨"value", true, .int32⟩

/-- A four-byte name length and a NUL follow the fixed portion. -/
def size (n : Nat) := 317 + n + Arrow.Writer.padding (317 + n)

def metadata (name : String) : KBytes :=
  fixed ++ (nameFragment (some name) ++ KBytes.zeros (Arrow.Writer.padding (317 + name.utf8ByteSize)))

def cursor (name : String) := 8 + size name.utf8ByteSize

/-- Admission is computed with natural numbers before emitting narrow words.
The local field cap charges all four declarations even for a schema-only stream. -/
def Fits (l : Caps) (n tail : Nat) : Prop :=
  0 < n ∧ size n < 2^31 ∧ size n ≤ l.record.ipc.metadataBytes ∧
    4 ≤ l.record.ipc.fields ∧ 8 + size n + tail ≤ l.maxBytes

inductive Refusal where
  | emptyName
  | width
  | metadataLimit
  | fieldLimit
  | byteLimit
  | suffix
  deriving Repr, DecidableEq

def check (l : Caps) (n tail : Nat) : Except Refusal Unit :=
  if n = 0 then .error .emptyName
  else if 2^31 ≤ size n then .error .width
  else if l.record.ipc.metadataBytes < size n then .error .metadataLimit
  else if l.record.ipc.fields < 4 then .error .fieldLimit
  else if l.maxBytes < 8 + size n + tail then .error .byteLimit
  else .ok ()

def frame (name : String) (tail : KBytes) : KBytes :=
  Arrow.StreamWriter.envelopeBytes (size name.utf8ByteSize) ++ (metadata name ++ tail)

/-- The continuation is opaque. No record or terminal checks here. -/
def prepend (l : Caps) (name : String) (tail : KBytes) : Except Refusal KBytes := do
  check l name.utf8ByteSize tail.len
  if !tail.wf then throw .suffix
  return frame name tail

def emptyStream (l : Caps) (name : String) := prepend l name Arrow.StreamWriter.eos

end Silmaril.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.SchemaWriter
