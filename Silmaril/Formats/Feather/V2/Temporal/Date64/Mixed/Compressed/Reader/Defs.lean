module

public import Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed.Reader.Defs
public import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Dispatch.Reader

/-! Opt-in BUFFER-compressed IPC V5 record. The original Message selects
one codec. Only descriptors change on expansion. The ordered logical
fields and original nodes govern the mixed DATE and timestamp reads. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed.Compressed

open Arrow

abbrev Limits := MixedDay.Dispatch.Limits

inductive Codec where
  | lz4 | zstd
  deriving DecidableEq, Repr

def Codec.tag : Codec → Nat
  | .lz4 => 0
  | .zstd => 1

inductive Error where
  | mixed (cause : Mixed.Error)
  | metadata (cause : BodyCompression.MetadataError)
  | unsupported (codec : Option Nat)
  | lz4 (cause : BodyCompression.Lz4Frame.Error)
  | zstd (cause : BodyCompression.Error)
  deriving DecidableEq, Repr

/-- The default applies only inside a present compression table. -/
def readCodec (ipc : Arrow.Limits) (msg : KBytes) : Except Error Codec := do
  match ← (BodyCompression.readBodyCodec ipc msg).mapError .metadata with
  | some 0 => return .lz4
  | some 1 => return .zstd
  | other => throw (.unsupported other)

/-- Only the descriptor count is used here. Keep the actual unit and
physical width for the column decoder. -/
def descriptor : Mixed.Field → Arrow.Field
  | .mixed f => MixedDay.Lz4.descriptorField f
  | .date name _ => ⟨name, true, .int32⟩

def expand (limits : Limits) (codec : Codec) (len : Nat) (body : KBytes) (ds : List Buffer) :
    Except Error (List KBytes) := do
  match codec with
  | .lz4 =>
    let bs ← (BodyCompression.Lz4Frame.readBody limits.lz4 len body ds).mapError .lz4
    return bs.map (·.bytes)
  | .zstd =>
    let bs ← (BodyCompression.readBuffers limits.zstd len body ds).mapError .zstd
    return bs.map (·.bytes)

def readPacked (obs : ObservationLimits) (schema : SchemaReader.Schema) (fields : List Mixed.Field)
    (batch : RecordBatch) (parts : List KBytes) : Except Mixed.Error Mixed.Result := do
  let (buffers, body) := Writer.packBuffers 0 parts
  let plan ← (MixedFlat.bindBatch {observation := obs} (fields.map Mixed.Field.layout)
    (MixedFlat.Timestamp.recordMetadata {batch with buffers} body.len) body).mapError .layout
  let columns ← Mixed.readColumns obs.ipc body 0 fields plan.assignment.groups
  return ⟨schema, batch.rowCount, columns⟩

/-- Check the full metadata against the selected tag and charge prior
rows before preflight and expansion. The plan caps the padded body. -/
def readWith (limits : Limits) (sch msg body : KBytes) (prior : Nat) (codec : Codec) :
    Except Error Mixed.Result := do
  let obs := limits.observation
  let schema ← (SchemaReader.readMessage obs.ipc sch).mapError (.mixed ∘ .ipc)
  if schema.endianness ≠ .little then throw (.mixed (.binding .bigEndian))
  let fields ← (schema.fields.zipIdx.mapM fun (f, i) => Mixed.bindField f i).mapError (.mixed ∘ .binding)
  let m ← (BodyCompression.readMetadataWith codec.tag obs.ipc (fields.map descriptor) msg).mapError .metadata
  if m.bodyLength > obs.ipc.bodyBytes then throw (.mixed (.ipc (.limit .bodyBytes)))
  (Body.checkBudget obs fields.length (prior + m.batch.rowCount)).mapError (.mixed ∘ .ipc)
  let parts ← expand limits codec m.bodyLength body m.batch.buffers
  (readPacked obs schema fields m.batch parts).mapError .mixed

def readRecord (limits : Limits) (sch msg body : KBytes) (prior : Nat) : Except Error Mixed.Result :=
  readCodec limits.observation.ipc msg >>= readWith limits sch msg body prior

end Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed.Compressed
