module

public import Silmaril.Formats.Arrow.FileReader.Defs
public import Silmaril.Formats.Arrow.BinaryView.Stream.Defs
import all Silmaril.Formats.Arrow.Metadata.Defs

/-! Opt-in modern little-endian IPC V5 file with one BinaryView or Utf8View
field and uncompressed record batches. No proof imports. -/

namespace Silmaril.Formats.Feather.V2.ByteView.File

open Arrow (Limits FileBlock Buffer FieldNode)
open Arrow.BinaryView

public structure Index where
  field : Schema.Field
  blocks : List FileBlock
  deriving DecidableEq, Repr

private def footerField (ipc : Limits) (s : KBytes) (t : Arrow.Table) :
    Except Arrow.Error Schema.Field := do
  let (_, fields) ← Arrow.schemaWith { ipc with fields := min 1 ipc.fields } s t
    (fun endian => if endian = 0 then .ok () else .error (.unsupported (.endianness endian)))
    (fun pos => Arrow.fieldWith s pos Arrow.viewFieldKind Schema.Field.mk)
  let [field] := fields | throw (.malformed .schemaOrder)
  return field

public def readFooter (ipc : Limits) (s : KBytes) : Except Arrow.Error Index := do
  let (field, blocks) ← Arrow.fileFooterWith ipc s (footerField ipc s)
  return ⟨field, blocks⟩

@[expose] public section

inductive Error where
  | ipc (cause : Arrow.Error)
  | schema (cause : Schema.MetadataError)
  | schemaMismatch
  | record (index : Nat) (cause : Stream.BatchError)
  deriving DecidableEq, Repr

/-- The count word address is relative to the metadata. The ordered
regions are relative to this block's body. -/
structure Record where
  block : FileBlock
  field : Schema.Field
  node : FieldNode
  countOffset : Nat
  validity : Buffer
  views : Buffer
  data : List Buffer
  values : Schema.Values field.kind

def original (b : FileBlock) (f : Schema.Field) {s : KBytes} {cap : Nat}
    (m : BatchMetadata s cap) (values : Schema.Values f.kind) : Record :=
  ⟨b, f, m.node, m.countOffset, m.validity, m.views, m.data.toList, values⟩

structure Observed where
  field : Schema.Field
  batches : List Record

def bytes : (k : Schema.Kind) → Schema.Values k → Nat
  | .binary, xs => Column.valueByteCount xs
  | .utf8, xs => (xs.map fun x => (x.map String.utf8ByteSize).getD 0).sum

def Record.output (rec : Record) : Nat := bytes rec.field.kind rec.values

/-- Both schemas and global coverage are checked even for an absent ordinal. -/
def readIndex (ipc : Limits) (input : KBytes) : Except Error Index := do
  let span ← (Arrow.FileReader.readFooterSpan ipc input).mapError .ipc
  let ix ← (readFooter ipc (input.slice span.start span.length)).mapError .ipc
  let env ← (Arrow.readEnvelope ipc input 8).mapError .ipc
  let .metadata size := env | throw (.ipc (.malformed .schemaOrder))
  if ¬ Arrow.FileReader.BlocksFit span.start (16 + size) ix.blocks then throw (.ipc (.malformed .batchLayout))
  let marker ← (Arrow.readEnvelope ipc input (span.start - 8)).mapError .ipc
  let .eos := marker | throw (.ipc (.malformed .trailingBytes))
  let field ← (Schema.readMessage ipc (input.slice 16 size)).mapError .schema
  if field ≠ ix.field then throw .schemaMismatch
  return ix

/-- Check both footer lengths before visiting the payload. Parse the
original variadic count and descriptor vector once. -/
def readBlock (ipc : Limits) (limits : Column.Limits) (input : KBytes) (f : Schema.Field)
    (b : FileBlock) : Except Stream.BatchError Record := do
  let env ← (Arrow.readEnvelope ipc input b.offset).mapError .envelope
  let .metadata size := env | throw (.envelope (.malformed .schemaOrder))
  if 8 + size ≠ b.metadataLength then throw (.envelope (.malformed .metadataLength))
  let m ← (readBatchMetadata ipc limits.dataBuffers (input.slice (b.offset + 8) size)).mapError .metadata
  if m.bodyLength ≠ b.bodyLength then throw (.body (.malformed .bodyLength))
  let body ← (Arrow.readBody ipc input (b.offset + 8 + size) m.bodyLength).mapError .body
  let values ← (Schema.readParsed ipc limits f m body).mapError .decode
  return original b f m values

/-- Only row and logical byte allowances decrease. The column reader
checks rows before slot selection and total bytes before UTF-8 conversion.
Shared references cost their full length on each occurrence. -/
def readBlocks (ipc : Limits) (limits : Column.Limits) (input : KBytes) (f : Schema.Field) :
    Nat → Nat → Nat → List FileBlock → Except Error (List Record)
  | _, _, _, [] => .ok []
  | i, rows, output, b :: bs => do
    let first ← (readBlock ipc { limits with rows, outputBytes := output } input f b).mapError (.record i)
    let rest ← readBlocks ipc limits input f (i + 1) (rows - first.node.length)
      (output - first.output) bs
    return first :: rest

def readAt (ipc : Limits) (limits : Column.Limits) (input : KBytes) (i : Nat) :
    Except Error (Option Record) := do
  let ix ← readIndex ipc input
  ix.blocks[i]?.mapM fun b => (readBlock ipc limits input ix.field b).mapError (.record i)

def read (ipc : Limits) (limits : Column.Limits) (input : KBytes) : Except Error Observed := do
  let ix ← readIndex ipc input
  return ⟨ix.field, ← readBlocks ipc limits input ix.field 0 limits.rows limits.outputBytes ix.blocks⟩

end
end Silmaril.Formats.Feather.V2.ByteView.File
