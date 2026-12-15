module

public import Silmaril.Formats.Arrow.FileReader.Defs
public import Silmaril.Formats.Arrow.RecursiveSchema.Batch.Rows.Defs
public import Silmaril.Formats.Arrow.RecursiveSchema.Writer.Defs
import all Silmaril.Formats.Arrow.Metadata.Defs

/-! Opt-in file index and single-block access for little-endian IPC V5
signed Int32, Int64, List and Struct. Only a selected record is checked
for uncompressed storage, physical layout and logical values. -/

namespace Silmaril.Formats.Feather.V2.Recursive.File

open Arrow (FileBlock)
open Arrow.RecursiveSchema

public structure Index where
  schema : Schema
  blocks : List FileBlock
  deriving Repr

public inductive Error where
  | ipc (cause : Arrow.Error)
  | schema (cause : Arrow.RecursiveSchema.Error)
  | schemaMismatch
  | frame (cause : Batch.Error)
  | rows (cause : Batch.Rows.Error)
  deriving DecidableEq, Repr

/-- Apply the Schema checks of Wire.rootFields directly to Footer.schema.
The shared footer reader checks the version and excludes dictionary blocks
and nonempty file metadata. -/
private def roots (s : KBytes) (t : Arrow.Table) : Except Arrow.Error (Nat × Nat) := do
  Arrow.tableShape t 4
  let endian ← Arrow.scalar s t 0 2
  if endian ≠ 0 then throw (.unsupported (.endianness endian))
  Arrow.emptyVector s t 2 4 4 .customMetadata
  Arrow.emptyVector s t 3 8 8 .schemaFeatures
  Arrow.vector s t 1 4 4

public def readFooter (lim : Limits) (s : KBytes) : Except Error Index := do
  let ((first, count), blocks) ← (Arrow.fileFooterWith lim.ipc s (roots s)).mapError .ipc
  let (fields, _) ← (readFieldsAt s (readFieldAt s lim.depth) count first lim.ipc.fields).mapError .schema
  return ⟨⟨fields⟩, blocks⟩

@[expose] public section

/-- Check the complete index, including both ordered field trees even with
no records. Optional names, nullability, kinds and children must agree.
Addresses and padding are outside this comparison. Contiguous aligned
coverage to EOS is stronger than Arrow's recommended physical order. -/
def readIndex (lim : Limits) (input : KBytes) : Except Error Index := do
  let span ← (Arrow.FileReader.readFooterSpan lim.ipc input).mapError .ipc
  let ix ← readFooter lim (input.slice span.start span.length)
  let env ← (Arrow.readEnvelope lim.ipc input 8).mapError .ipc
  let .metadata size := env | throw (.ipc (.malformed .schemaOrder))
  if ¬ Arrow.FileReader.BlocksFit span.start (16 + size) ix.blocks then throw (.ipc (.malformed .batchLayout))
  let marker ← (Arrow.readEnvelope lim.ipc input (span.start - 8)).mapError .ipc
  let .eos := marker | throw (.ipc (.malformed .trailingBytes))
  let leading ← (readMessage lim (input.slice 16 size)).mapError .schema
  if !Writer.equalFields (Writer.equalField lim.depth) leading.fields ix.schema.fields then
    throw .schemaMismatch
  return ix

structure Selected where
  next : Nat
  slots : Nat
  observation : Batch.Rows.Observation
  deriving Repr

/-- Check each declared extent before the native frame reader opens the
body. The bounded envelope and metadata header are read again by readFrame.
A standalone block call does not validate global file geometry. -/
def readBlock (limits : Batch.Limits) (schema : Schema) (input : KBytes) (b : FileBlock) :
    Except Error Selected := do
  let ipc := limits.schema.ipc
  let env ← (Arrow.readEnvelope ipc input b.offset).mapError .ipc
  let .metadata size := env | throw (.frame .expectedRecord)
  if 8 + size ≠ b.metadataLength then throw (.ipc (.malformed .metadataLength))
  let header ← (Wire.batchHeader ipc (input.slice (b.offset + 8) size)).mapError .ipc
  if header.bodyLength ≠ b.bodyLength then throw (.ipc (.malformed .bodyLength))
  let f ← (Batch.readFrame limits schema input b.offset).mapError .frame
  let rows ← (Batch.Rows.decode f).mapError .rows
  return ⟨f.next, f.layout.fields.next.slots, rows⟩

/-- Validate the index before lookup. Only the chosen payload is decoded,
with fresh row and physical slot limits. -/
def readAt (limits : Batch.Limits) (input : KBytes) (i : Nat) :
    Except Error (Option (Schema × Selected)) := do
  let ix ← readIndex limits.schema input
  match ix.blocks[i]? with
  | none => return none
  | some b => return some (ix.schema, ← readBlock limits ix.schema input b)

end
end Silmaril.Formats.Feather.V2.Recursive.File
