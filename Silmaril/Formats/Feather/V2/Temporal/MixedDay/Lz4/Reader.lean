module

public import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Reader.Defs
public import Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Defs
public import Silmaril.Formats.Arrow.Writer.Defs

/-! Opt-in record reader for BUFFER/LZ4_FRAME. The caller supplies the
normalized schema and the delimited metadata and body of one record.
There is no file-level codec dispatch. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.Temporal.MixedDay.Lz4

open Arrow

inductive Error where
  | ipc (cause : Arrow.Error)
  | binding (cause : MixedFlat.Timestamp.Error)
  | metadata (cause : BodyCompression.MetadataError)
  | compression (cause : BodyCompression.Lz4Frame.Error)
  | record (cause : MixedFlat.Timestamp.BatchError)
  deriving DecidableEq, Repr

/-- The compressed metadata parser needs only the descriptor count per
field. A timestamp has two buffers and keeps its full binding for reads. -/
def descriptorField (f : MixedFlat.Timestamp.Field) : Arrow.Field :=
  ⟨f.name, f.nullable, match f.kind with
    | .utf8 => .utf8
    | .int32 | .timestamp _ => .int32⟩

/-- Read one original batch. Interpret the columns by position in the
given schema, including signed INT32 days at nullable DATE/DAY fields.
The codec preflights all prefixes and expansion budgets. Repack only the
logical bytes, keeping the nodes and replacing the physical descriptors. -/
def readRecord (limits : ObservationLimits) (codec : BodyCompression.Lz4Frame.Limits)
    (schema : SchemaReader.Schema) (prior : Nat) (message body : KBytes) :
    Except Error MixedFlat.Timestamp.Batch := do
  if schema.endianness ≠ .little then throw (.binding .bigEndian)
  if schema.fields.length > limits.ipc.fields then throw (.ipc (.limit .fields))
  let fields ← (schema.fields.zipIdx.mapM fun (f, i) => Reader.bindField f i).mapError .binding
  let m ← (BodyCompression.readLz4Metadata limits.ipc (fields.map descriptorField) message).mapError .metadata
  if m.bodyLength > limits.ipc.bodyBytes then throw (.ipc (.limit .bodyBytes))
  (Body.checkBudget limits fields.length (prior + m.batch.rowCount)).mapError .ipc
  let out ← (BodyCompression.Lz4Frame.readBody codec m.bodyLength body m.batch.buffers).mapError .compression
  let (buffers, logical) := Writer.packBuffers 0 (out.map (·.bytes))
  (MixedFlat.Timestamp.readParsed limits fields {m.batch with buffers} logical.len logical).mapError .record

end Silmaril.Formats.Feather.V2.Temporal.MixedDay.Lz4
