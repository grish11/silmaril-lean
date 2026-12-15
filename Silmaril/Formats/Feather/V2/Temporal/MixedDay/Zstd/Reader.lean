module

public import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Lz4.Reader

/-! Opt-in BUFFER/ZSTD reader for one delimited mixed RecordBatch.
The caller supplies the logical schema and the prior row count. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.Temporal.MixedDay.Zstd

open Arrow

inductive Error where
  | ipc (cause : Arrow.Error)
  | binding (cause : MixedFlat.Timestamp.Error)
  | metadata (cause : BodyCompression.MetadataError)
  | compression (cause : BodyCompression.Error)
  | record (cause : MixedFlat.Timestamp.BatchError)
  deriving DecidableEq, Repr

/-- Use the same positional binding and descriptor counts as the LZ4
reader. Preflight and expand the original ZSTD buffers, then replace
only the descriptors for the mixed column reader. -/
def readRecord (limits : BodyCompression.Limits) (schema : SchemaReader.Schema) (prior : Nat)
    (message body : KBytes) : Except Error MixedFlat.Timestamp.Batch := do
  let obs := limits.observation
  if schema.endianness ≠ .little then throw (.binding .bigEndian)
  if schema.fields.length > obs.ipc.fields then throw (.ipc (.limit .fields))
  let fields ← (schema.fields.zipIdx.mapM fun (f, i) => Reader.bindField f i).mapError .binding
  let m ← (BodyCompression.readMetadata obs.ipc (fields.map Lz4.descriptorField) message).mapError .metadata
  (Body.checkBudget obs fields.length (prior + m.batch.rowCount)).mapError .ipc
  let out ← (BodyCompression.readBuffers limits m.bodyLength body m.batch.buffers).mapError .compression
  let (buffers, logical) := Writer.packBuffers 0 (out.map (·.bytes))
  (MixedFlat.Timestamp.readParsed obs fields {m.batch with buffers} logical.len logical).mapError .record

end Silmaril.Formats.Feather.V2.Temporal.MixedDay.Zstd
