module

public import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Lz4.Reader

/-! Opt-in homogeneous BUFFER/LZ4_FRAME files. Each indexed record
uses the existing bounded mixed DAY reader. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.Temporal.MixedDay.Lz4.File

open Arrow
open MixedFlat.Timestamp (Batch)

structure Index where
  schema : SchemaReader.Schema
  fields : List MixedFlat.Timestamp.Field
  blocks : List FileBlock

inductive Error where
  | ipc (cause : Arrow.Error)
  | schemaMismatch
  | binding (cause : MixedFlat.Timestamp.Error)
  | noBatch (ordinal : Nat)
  | record (ordinal : Nat) (cause : Lz4.Error)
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
  let fields ← (schema.fields.zipIdx.mapM fun (f, i) => MixedDay.Reader.bindField f i).mapError .binding
  return ⟨schema, fields, footer.blocks⟩

/-- The prefix must match the indexed metadata extent. The codec compares
the Message body length to the length of this exact indexed slice. -/
def readBlock (limits : ObservationLimits) (codec : BodyCompression.Lz4Frame.Limits)
    (input : KBytes) (schema : SchemaReader.Schema) (prior : Nat) (b : FileBlock) :
    Except Lz4.Error Batch := do
  let env ← (readEnvelope limits.ipc input b.offset).mapError .ipc
  let .metadata size := env | throw (.ipc (.malformed .metadataLength))
  if 8 + size ≠ b.metadataLength then throw (.ipc (.malformed .metadataLength))
  let body ← (Arrow.readBody limits.ipc input (b.offset + b.metadataLength) b.bodyLength).mapError .ipc
  Lz4.readRecord limits codec schema prior (input.slice (b.offset + 8) size) body

/-- Charge rows and cells cumulatively. Physical, expanded and repacked
byte limits apply to each record separately. -/
def readBlocks (limits : ObservationLimits) (codec : BodyCompression.Lz4Frame.Limits)
    (input : KBytes) (schema : SchemaReader.Schema) :
    Nat → Nat → List FileBlock → Except Error (List Batch)
  | _, _, [] => .ok []
  | i, prior, b :: bs => do
    let batch ← (readBlock limits codec input schema prior b).mapError (.record i)
    let rest ← readBlocks limits codec input schema (i + 1) (prior + batch.rowCount) bs
    return batch :: rest

/-- Validate the index and read just one batch, charging only its rows
and cells. Success does not validate the other record bodies. -/
def readAt (limits : ObservationLimits) (codec : BodyCompression.Lz4Frame.Limits)
    (input : KBytes) (i : Nat) : Except Error MixedDay.Reader.Result := do
  let ix ← readIndex limits.ipc input
  let some b := ix.blocks[i]? | throw (.noBatch i)
  let batch ← (readBlock limits codec input ix.schema 0 b).mapError (.record i)
  return ⟨ix.schema, ⟨ix.fields, [batch]⟩⟩

/-- Visit every record in footer order, including empty batches. The
logical schema distinguishes DATE/DAY from ordinary INT32 storage. -/
def read (limits : ObservationLimits) (codec : BodyCompression.Lz4Frame.Limits)
    (input : KBytes) : Except Error MixedDay.Reader.Result := do
  let ix ← readIndex limits.ipc input
  let batches ← readBlocks limits codec input ix.schema 0 0 ix.blocks
  return ⟨ix.schema, ⟨ix.fields, batches⟩⟩

end Silmaril.Formats.Feather.V2.Temporal.MixedDay.Lz4.File
