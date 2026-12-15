module

public import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Lz4.Reader
public import Silmaril.Formats.Feather.V2.Temporal.Metadata.Lz4.Defs
public import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Defs

/-! Independent V5 record evidence for the existing bounded LZ4 frame
profile. Each compressed payload has at most one independent data block.
Neither the metadata parser nor the codec is run to define membership. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.Temporal.MixedDay.Lz4

open Arrow
open BodyCompression.Lz4Frame (Expanded)

/-- Choose the byte tree for the logical column witnesses. This uses only
the witnessed contents and physical descriptor, regardless of how the
witness stored the bytes. A literal is the exact slice after the -1 word. -/
def piece (body : KBytes) (b : Expanded) : KBytes :=
  match b.plan.lengthPrefix with
  | .empty => KBytes.empty
  | .literal => BodyCompression.payload body b.plan.wire
  | .compressed _ => BodyCompression.Internal.pack b.bytes.toList

def packed (body : KBytes) (bs : List Expanded) : List Buffer × KBytes :=
  Writer.packBuffers 0 (bs.map (piece body))

/-- Logical body size from the signed length plans, including alignment. -/
def paddedSize (bs : List Expanded) : Nat :=
  (bs.map fun b => b.plan.expandedLength + Writer.padding b.plan.expandedLength).sum

/-- The original signed words, offsets, aligned extents and frame
denotations are in BodyWire. Assignment consumes every expanded buffer
in order with the original field nodes, including their null counts. -/
structure RecordAt (limits : ObservationLimits) (codec : BodyCompression.Lz4Frame.Limits)
    (schema : SchemaReader.Schema) (prior : Nat) (message body : KBytes) (batch : MixedFlat.Timestamp.Batch) where
  fields : List MixedFlat.Timestamp.Field
  little : schema.endianness = .little
  width : schema.fields.length ≤ limits.ipc.fields
  binding : List.Forall₂ Storage schema.fields fields
  record : RecordBatch
  metadata : Metadata.Lz4.BatchAt limits.ipc message record body.len
  nodes : record.nodes.length = fields.length
  arity : record.buffers.length = ((fields.map descriptorField).map fun f => f.type.bufferCount).sum
  physicalLimit : body.len ≤ limits.ipc.bodyBytes
  rowLimit : prior + record.rowCount ≤ limits.totalRows
  cellLimit : fields.length * (prior + record.rowCount) ≤ limits.totalCells
  expanded : List Expanded
  wire : BodyCompression.Lz4Frame.BodyWire codec body.len body record.buffers expanded
  logicalLimit : paddedSize expanded ≤ limits.ipc.bodyBytes
  assignment : MixedFlat.Assignment record.rowCount (fields.map MixedFlat.Timestamp.Field.layout)
    record.nodes [] (packed body expanded).1
  rows : batch.rowCount = record.rowCount
  columns : ColumnsWire (packed body expanded).2 fields assignment.groups batch.columns

end Silmaril.Formats.Feather.V2.Temporal.MixedDay.Lz4
