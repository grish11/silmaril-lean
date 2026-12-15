module

public import Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed.Reader.Defs
public import Silmaril.Formats.Arrow.DateFile.Defs

/-! Opt-in uncompressed IPC V5 file reads. Check both logical schemas
and index coverage once. Only visited records incur payload checks. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed.File

open Arrow

structure Index where
  schema : SchemaReader.Schema
  fields : List Mixed.Field
  blocks : List FileBlock

/-- Retain the schema even in files with no record blocks. -/
structure Table where
  schema : SchemaReader.Schema
  batches : List Mixed.Result
  deriving DecidableEq

inductive Error where
  | ipc (cause : Arrow.Error)
  | schemaMismatch
  | binding (cause : MixedFlat.Timestamp.Error)
  | record (ordinal : Nat) (cause : Mixed.Error)
  deriving DecidableEq, Repr

/-- Check contiguous coverage, the pre-footer marker and both logical
schemas before binding any physical fields. -/
def readIndex (ipc : Limits) (input : KBytes) : Except Error Index := do
  let span ← (FileReader.readFooterSpan ipc input).mapError .ipc
  let footer ← (SchemaReader.readFileFooter ipc (input.slice span.start span.length)).mapError .ipc
  let env ← (readEnvelope ipc input 8).mapError .ipc
  let .metadata size := env | throw (.ipc (.malformed .schemaOrder))
  if footer.blocks.length > ipc.batches then throw (.ipc (.limit .batches))
  if ¬ FileReader.BlocksFit span.start (16 + size) footer.blocks then throw (.ipc (.malformed .batchLayout))
  let marker ← (readEnvelope ipc input (span.start - 8)).mapError .ipc
  let .eos := marker | throw (.ipc (.malformed .trailingBytes))
  let schema ← (SchemaReader.readMessage ipc (input.slice 16 size)).mapError .ipc
  if schema ≠ footer.schema then throw .schemaMismatch
  if schema.endianness ≠ .little then throw (.binding .bigEndian)
  if schema.fields.length > ipc.fields then throw (.ipc (.limit .fields))
  let fields ← (schema.fields.zipIdx.mapM fun (f, i) => Mixed.bindField f i).mapError .binding
  return ⟨schema, fields, footer.blocks⟩

/-- Check the prefix against the indexed metadata extent. The batch
plan compares the Message body length to the exact indexed body length.
Reuse the index binding and the record reader's original column fold. -/
def readBlock (limits : ObservationLimits) (input : KBytes) (ix : Index) (prior : Nat) (b : FileBlock) :
    Except Mixed.Error Mixed.Result := do
  let env ← (readEnvelope limits.ipc input b.offset).mapError .ipc
  let .metadata size := env | throw (.ipc (.malformed .metadataLength))
  if 8 + size ≠ b.metadataLength then throw (.ipc (.malformed .metadataLength))
  let body ← (readBody limits.ipc input (b.offset + b.metadataLength) b.bodyLength).mapError .ipc
  let message ← (Arrow.readMessage limits.ipc (DateFile.metadataSlice input b)).mapError .ipc
  let .recordBatch batch := message.header | throw (.ipc (.malformed .batchLayout))
  (Body.checkBudget limits ix.fields.length (prior + batch.rowCount)).mapError .ipc
  let plan ← (MixedFlat.bindBatch {observation := limits} (ix.fields.map Mixed.Field.layout)
    (MixedFlat.Timestamp.recordMetadata batch message.bodyLength) body).mapError .layout
  let columns ← Mixed.readColumns limits.ipc body 0 ix.fields plan.assignment.groups
  return ⟨ix.schema, batch.rowCount, columns⟩

def readBlocks (limits : ObservationLimits) (input : KBytes) (ix : Index) :
    Nat → Nat → List FileBlock → Except Error (List Mixed.Result)
  | _, _, [] => .ok []
  | i, prior, b :: bs => do
    let batch ← (readBlock limits input ix prior b).mapError (.record i)
    let rest ← readBlocks limits input ix (i + 1) (prior + batch.rowCount) bs
    return batch :: rest

/-- An absent ordinal returns none. A selected batch starts at zero
prior rows, regardless of its ordinal. -/
def readAt (limits : ObservationLimits) (input : KBytes) (i : Nat) : Except Error (Option Mixed.Result) := do
  let ix ← readIndex limits.ipc input
  ix.blocks[i]?.mapM fun b => (readBlock limits input ix 0 b).mapError (.record i)

/-- Preserve each indexed record, even a record of length zero. -/
def read (limits : ObservationLimits) (input : KBytes) : Except Error Table := do
  let ix ← readIndex limits.ipc input
  let batches ← readBlocks limits input ix 0 0 ix.blocks
  return ⟨ix.schema, batches⟩

end Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed.File
