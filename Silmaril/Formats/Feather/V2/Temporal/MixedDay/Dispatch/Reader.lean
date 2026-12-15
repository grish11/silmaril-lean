module

public import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Zstd.Reader

/-! Opt-in IPC V5 per-record compression. In Arrow
[Message.fbs](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Message.fbs)
the RecordBatch owns the optional BodyCompression table. Its default
codec applies only if the table is present. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.Temporal.MixedDay.Dispatch

open Arrow

/-- All modes share the IPC and table budgets in `zstd.observation`.
The remaining limits apply only to the named codec. -/
structure Limits where
  zstd : BodyCompression.Limits := {}
  lz4 : BodyCompression.Lz4Frame.Limits := {}

abbrev Limits.observation (l : Limits) : ObservationLimits := l.zstd.observation

inductive Codec where
  | plain | lz4 | zstd
  deriving DecidableEq, Repr

inductive Error where
  | ipc (cause : Arrow.Error)
  | binding (cause : MixedFlat.Timestamp.Error)
  | plain (cause : MixedFlat.Timestamp.BatchError)
  | metadata (cause : BodyCompression.MetadataError)
  | unknownCodec (tag : Nat)
  | lz4 (cause : Lz4.Error)
  | zstd (cause : Zstd.Error)
  deriving DecidableEq, Repr

/-- Probe the method and codec. The selected reader still checks the
entire metadata, including the compression table's shape. -/
def readCodec (ipc : Arrow.Limits) (message : KBytes) : Except Error Codec := do
  match ← (BodyCompression.readBodyCodec ipc message).mapError .metadata with
  | none => return .plain
  | some 0 => return .lz4
  | some 1 => return .zstd
  | some tag => throw (.unknownCodec tag)

/-- Read a delimited uncompressed record in its original body. -/
def readPlain (obs : ObservationLimits) (schema : SchemaReader.Schema) (prior : Nat)
    (message body : KBytes) : Except Error MixedFlat.Timestamp.Batch := do
  if schema.endianness ≠ .little then throw (.binding .bigEndian)
  if schema.fields.length > obs.ipc.fields then throw (.ipc (.limit .fields))
  let fields ← (schema.fields.zipIdx.mapM fun (f, i) => Reader.bindField f i).mapError .binding
  let m ← (Arrow.readMessage obs.ipc message).mapError .ipc
  let .recordBatch r := m.header | throw (.plain .expectedRecordBatch)
  (Body.checkBudget obs fields.length (prior + r.rowCount)).mapError .ipc
  (MixedFlat.Timestamp.readParsed obs fields r m.bodyLength body).mapError .plain

def readWith (limits : Limits) (schema : SchemaReader.Schema) (prior : Nat)
    (message body : KBytes) : Codec → Except Error MixedFlat.Timestamp.Batch
  | .plain => readPlain limits.observation schema prior message body
  | .lz4 => (Lz4.readRecord limits.observation limits.lz4 schema prior message body).mapError .lz4
  | .zstd => (Zstd.readRecord limits.zstd schema prior message body).mapError .zstd

/-- A failed probe or selected read ends this record. -/
def readRecord (limits : Limits) (schema : SchemaReader.Schema) (prior : Nat)
    (message body : KBytes) : Except Error MixedFlat.Timestamp.Batch :=
  readCodec limits.observation.ipc message >>= readWith limits schema prior message body

end Silmaril.Formats.Feather.V2.Temporal.MixedDay.Dispatch
