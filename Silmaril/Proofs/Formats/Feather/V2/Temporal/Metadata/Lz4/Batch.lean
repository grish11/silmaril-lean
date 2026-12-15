module

public import Silmaril.Formats.Feather.V2.Temporal.Metadata.Lz4.Defs
import all Silmaril.Formats.Arrow.Metadata.Defs
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Metadata.Schema

namespace Silmaril.Proofs.Formats.Feather.V2.Temporal.Metadata.Lz4

open Silmaril.Formats.Arrow
open Silmaril.Formats.Feather.V2.Temporal.Metadata.Lz4

public theorem read_metadata_with {codecId : Nat} {limits : Limits} {s : KBytes} {record : RecordBatch} {length : Nat}
    (w : BatchAt limits s record length codecId) {fields : List Field}
    (width : fields.length ≤ limits.fields) (count : record.nodes.length = fields.length)
    (arity : record.buffers.length = (fields.map fun f => f.type.bufferCount).sum) :
    BodyCompression.readMetadataWith codecId limits fields s = .ok ⟨record, length⟩ := by
  have nodes := map_entries w.nodes (readNodeAt s w.nodeStart) (by
    intro i node h
    simp [readNodeAt, long h.1, long h.2, bind, Except.bind, pure, Except.pure])
  have buffers := map_entries w.buffers (readBufferAt s w.bufferStart) (by
    intro i b h
    simp [readBufferAt, long h.1, long h.2, bind, Except.bind, pure, Except.pure])
  have vectors : batchVectors limits s (view w.msg.payload) =
      .ok ⟨record.rowCount, w.nodeStart, record.nodes.length, w.bufferStart, record.buffers.length⟩ := by
    simp [batchVectors, shape w.shape, number w.rows w.msg.layout.objectBounds.2, w.signed,
      Nat.not_lt.mpr w.budget, elements w.nodeVector, elements w.bufferVector, check,
      bind, Except.bind, pure, Except.pure]
  have compression : BodyCompression.checkCompression codecId s (view w.msg.payload) = .ok () := by
    have inside := w.layout.objectBounds.2
    simp [BodyCompression.checkCompression, bodyCompression, link w.reference, Option.mapM,
      layout w.msg.header.source w.layout, shape w.slots, number w.codec inside, number w.method inside,
      Except.mapError, bind, Except.bind, pure, Except.pure]
  rw [count] at nodes
  rw [arity] at buffers
  simp only [FieldType.bufferCount] at buffers
  simp [BodyCompression.readMetadataWith, BodyCompression.readMetadataFor, BodyCompression.compressedMessageParts,
    Nat.not_lt.mpr w.msg.header.budget, message_at w.msg (by decide), vectors,
    Nat.not_lt.mpr width, count, compression, empty w.variadic, arity, FieldType.bufferCount, nodes, buffers,
    Except.mapError, bind, Except.bind, pure, Except.pure]
  rfl

public theorem read_metadata {limits : Limits} {s : KBytes} {record : RecordBatch} {length : Nat}
    (w : BatchAt limits s record length) {fields : List Field}
    (width : fields.length ≤ limits.fields) (count : record.nodes.length = fields.length)
    (arity : record.buffers.length = (fields.map fun f => f.type.bufferCount).sum) :
    BodyCompression.readLz4Metadata limits fields s = .ok ⟨record, length⟩ :=
  read_metadata_with w width count arity

end Silmaril.Proofs.Formats.Feather.V2.Temporal.Metadata.Lz4
