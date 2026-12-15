module

public import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Zstd.Reader
public import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Defs
public import Silmaril.Formats.Feather.V2.Temporal.Metadata.Lz4.Defs
public import Silmaril.Formats.Arrow.BodyCompression.Thms
public import Silmaril.Formats.Compression.Zstd.Format.Defs

/-! Independent mixed IPC V5 BUFFER/ZSTD record witnesses. Each framed
payload is one dictionary-free standard frame with an exact trailer. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.Temporal.MixedDay.Zstd

open Arrow
open BodyCompression (ExpandedBuffer)

/-- Empty descriptors have no prefix. IPC -1 stores the remaining bytes
verbatim. A nonnegative length specifies exactly the content size of
one frame, using the header grammar and the stateful block relation. -/
def BufferAt (limits : BodyCompression.Limits) (body : KBytes) (b : ExpandedBuffer) : Prop :=
  let wire := b.plan.wire
  let input := (body.toList.drop (wire.offset + 8)).take (wire.length - 8)
  BodyCompression.EncodingWire body wire b.plan.encoding ∧ b.bytes.wf = true ∧
  b.bytes.len = b.plan.expandedLength ∧
  match b.plan.encoding with
  | .empty => b.bytes.toList = []
  | .literal => b.bytes.toList = input
  | .zstd declared => ∃ h,
      Compression.Zstd.Format.Admitted ⟨declared, limits.commandsPerBlock⟩ input b.bytes.toList h ∧
        h.windowSize ≤ limits.zstdWindow

/-- The work bound covers every charge of the original block headers.
The independent frame witnesses imply such a charge exists. -/
structure BodyAt (limits : BodyCompression.Limits) (body : KBytes)
    (wires : List Buffer) (bs : List ExpandedBuffer) : Prop where
  source : body.wf = true
  aligned : body.len % 8 = 0
  physical : body.len ≤ limits.observation.ipc.bodyBytes
  count : wires.length ≤ BodyCompression.descriptorCap limits
  layout : BuffersFit body.len 0 wires
  descriptors : bs.map (·.plan.wire) = wires
  exact : ∀ b ∈ bs, BufferAt limits body b
  expanded : (bs.map (·.bytes.len)).sum ≤ limits.expandedBytes
  perBuffer : ∀ b ∈ bs, BodyCompression.Internal.wireCharge b.plan + b.bytes.len ≤ limits.bufferBytes
  compressed : (bs.map (BodyCompression.Internal.wireCharge ·.plan)).sum ≤ limits.compressedBytes
  work : ∀ w, BodyCompression.PlansCharge limits body (bs.map (·.plan)) {} w → w.Fits limits

/-- The native tree depends on the mode and witnessed contents. -/
def piece (body : KBytes) (b : ExpandedBuffer) : KBytes :=
  match b.plan.encoding with
  | .empty => KBytes.empty
  | .literal => BodyCompression.payload body b.plan.wire
  | .zstd _ => BodyCompression.Internal.pack b.bytes.toList

def packed (body : KBytes) (bs : List ExpandedBuffer) : List Buffer × KBytes :=
  Writer.packBuffers 0 (bs.map (piece body))

def paddedSize (bs : List ExpandedBuffer) : Nat :=
  (bs.map fun b => b.plan.expandedLength + Writer.padding b.plan.expandedLength).sum

/-- The ZSTD tag must be stored. The message length equals the supplied
aligned body extent. Assignment uses the original nodes and repacked
descriptors in field order, with the logical DAY and timestamp bindings. -/
structure RecordAt (limits : BodyCompression.Limits) (schema : SchemaReader.Schema)
    (prior : Nat) (message body : KBytes) (batch : MixedFlat.Timestamp.Batch) where
  fields : List MixedFlat.Timestamp.Field
  little : schema.endianness = .little
  width : schema.fields.length ≤ limits.observation.ipc.fields
  binding : List.Forall₂ Storage schema.fields fields
  record : RecordBatch
  metadata : Metadata.Lz4.BatchAt limits.observation.ipc message record body.len 1
  nodes : record.nodes.length = fields.length
  arity : record.buffers.length = ((fields.map Lz4.descriptorField).map fun f => f.type.bufferCount).sum
  rowLimit : prior + record.rowCount ≤ limits.observation.totalRows
  cellLimit : fields.length * (prior + record.rowCount) ≤ limits.observation.totalCells
  expanded : List ExpandedBuffer
  wire : BodyAt limits body record.buffers expanded
  logicalLimit : paddedSize expanded ≤ limits.observation.ipc.bodyBytes
  assignment : MixedFlat.Assignment record.rowCount (fields.map MixedFlat.Timestamp.Field.layout)
    record.nodes [] (packed body expanded).1
  rows : batch.rowCount = record.rowCount
  columns : ColumnsWire (packed body expanded).2 fields assignment.groups batch.columns

end Silmaril.Formats.Feather.V2.Temporal.MixedDay.Zstd
