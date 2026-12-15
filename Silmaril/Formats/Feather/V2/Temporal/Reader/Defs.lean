module

public import Silmaril.Formats.Arrow.FileReader.Defs
public import Silmaril.Formats.Arrow.MixedFlat.Timestamp.Defs

/-! Opt-in uncompressed IPC V5 file reader for ordered INT32, UTF8 and
TIMESTAMP columns. There is no change to the flat Feather file reader. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.Temporal.Reader

open Arrow
open MixedFlat.Timestamp (Batch)

inductive Error where
  | ipc (cause : Arrow.Error)
  | schemaMismatch
  | binding (cause : MixedFlat.Timestamp.Error)
  | record (index : Nat) (cause : MixedFlat.Timestamp.BatchError)
  deriving DecidableEq, Repr

/-- Check both lengths before allowing the native reader to slice the body.
The bounded metadata is parsed again by readRecord on the same input. -/
def readBlock (limits : ObservationLimits) (input : KBytes) (fields : List MixedFlat.Timestamp.Field)
    (prior : Nat) (block : FileBlock) : Except MixedFlat.Timestamp.BatchError Batch := do
  let env ← (readEnvelope limits.ipc input block.offset).mapError .envelope
  let .metadata size := env | throw .expectedRecordBatch
  if 8 + size ≠ block.metadataLength then throw (.metadata (.malformed .metadataLength))
  let msg ← (readMessage limits.ipc (input.slice (block.offset + 8) size)).mapError .metadata
  if msg.bodyLength ≠ block.bodyLength then throw (.body (.malformed .bodyLength))
  let (batch, _) ← MixedFlat.Timestamp.readRecord limits input fields prior block.offset size
  return batch

/-- Visit the validated footer index in order. Empty batches keep their
position. The native record reader charges both cumulative rows and cells. -/
def readBlocks (limits : ObservationLimits) (input : KBytes) (fields : List MixedFlat.Timestamp.Field) :
    Nat → Nat → List FileBlock → Except Error (List Batch)
  | _, _, [] => .ok []
  | index, prior, block :: blocks => do
    let batch ← (readBlock limits input fields prior block).mapError (.record index)
    let tail ← readBlocks limits input fields (index + 1) (prior + batch.rowCount) blocks
    return batch :: tail

/-- Read a bounded Feather V2 file. Compare the normalized schemas, including
units, optional zones and nullability, before binding any fields. An absent
zone and exactly UTC are admitted. The file marker precedes the footer. -/
def read (limits : ObservationLimits) (input : KBytes) : Except Error MixedFlat.Timestamp.Stream := do
  let ipc := limits.ipc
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
  let fields ← (schema.fields.zipIdx.mapM fun (f, i) => MixedFlat.Timestamp.bindField f i).mapError .binding
  let batches ← readBlocks limits input fields 0 0 footer.blocks
  return ⟨fields, batches⟩

end Silmaril.Formats.Feather.V2.Temporal.Reader
