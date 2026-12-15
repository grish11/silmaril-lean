module

public import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Dispatch.Reader
public import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Lz4.Defs
public import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Zstd.Defs

@[expose] public section

namespace Silmaril.Formats.Feather.V2.Temporal.MixedDay.Dispatch

open Arrow

/-- Uncompressed metadata has no compression table. Assignment and
nullable slots refer directly to the aligned original body. -/
structure PlainAt (limits : ObservationLimits) (schema : SchemaReader.Schema)
    (prior : Nat) (message body : KBytes) (batch : MixedFlat.Timestamp.Batch) where
  fields : List MixedFlat.Timestamp.Field
  little : schema.endianness = .little
  width : schema.fields.length ≤ limits.ipc.fields
  binding : List.Forall₂ Storage schema.fields fields
  record : RecordBatch
  metadata : Metadata.BatchAt limits.ipc message record body.len
  source : body.wf = true
  aligned : body.len % 8 = 0
  physicalLimit : body.len ≤ limits.ipc.bodyBytes
  ordered : BuffersFit body.len 0 record.buffers
  rowLimit : prior + record.rowCount ≤ limits.totalRows
  cellLimit : fields.length * (prior + record.rowCount) ≤ limits.totalCells
  assignment : MixedFlat.Assignment record.rowCount (fields.map MixedFlat.Timestamp.Field.layout)
    record.nodes [] record.buffers
  rows : batch.rowCount = record.rowCount
  columns : ColumnsWire body fields assignment.groups batch.columns

/-- Independent metadata and ordered column witnesses on the same
windows. Each compressed alternative includes its own expansion law. -/
def RecordAt (limits : Limits) (schema : SchemaReader.Schema) (prior : Nat)
    (message body : KBytes) (batch : MixedFlat.Timestamp.Batch) : Codec → Prop
  | .plain => Nonempty (PlainAt limits.observation schema prior message body batch)
  | .lz4 => Nonempty (Lz4.RecordAt limits.observation limits.lz4 schema prior message body batch)
  | .zstd => Nonempty (Zstd.RecordAt limits.zstd schema prior message body batch)

/-- Representation check on the original compressed body tree. -/
def Codec.Fits (codec : Codec) (body : KBytes) : Prop :=
  match codec with
  | .plain => True
  | .lz4 | .zstd => BodyCompression.Internal.compactSource 32 body = true

end Silmaril.Formats.Feather.V2.Temporal.MixedDay.Dispatch
