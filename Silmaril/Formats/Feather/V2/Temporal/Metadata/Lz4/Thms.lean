module

public import Silmaril.Formats.Feather.V2.Temporal.Metadata.Lz4.Defs
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Metadata.Lz4.Batch

public section

namespace Silmaril.Formats.Feather.V2.Temporal.Metadata.Lz4

open Arrow

/-- Recover the original nodes, descriptors and body length for the expected BUFFER codec. -/
theorem read_metadata_with {codecId : Nat} {limits : Limits} {s : KBytes} {record : RecordBatch} {length : Nat}
    (w : BatchAt limits s record length codecId) {fields : List Field}
    (width : fields.length ≤ limits.fields) (count : record.nodes.length = fields.length)
    (arity : record.buffers.length = (fields.map fun f => f.type.bufferCount).sum) :
    BodyCompression.readMetadataWith codecId limits fields s = .ok ⟨record, length⟩ :=
  Proofs.Formats.Feather.V2.Temporal.Metadata.Lz4.read_metadata_with w width count arity

/-- Recover the original nodes, descriptors and body length for BUFFER/LZ4_FRAME. -/
theorem read_metadata {limits : Limits} {s : KBytes} {record : RecordBatch} {length : Nat}
    (w : BatchAt limits s record length) {fields : List Field}
    (width : fields.length ≤ limits.fields) (count : record.nodes.length = fields.length)
    (arity : record.buffers.length = (fields.map fun f => f.type.bufferCount).sum) :
    BodyCompression.readLz4Metadata limits fields s = .ok ⟨record, length⟩ :=
  Proofs.Formats.Feather.V2.Temporal.Metadata.Lz4.read_metadata w width count arity

end Silmaril.Formats.Feather.V2.Temporal.Metadata.Lz4
