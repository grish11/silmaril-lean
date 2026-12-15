module

public import Silmaril.Formats.Feather.V2.Temporal.Metadata.Defs

/-! V5 RecordBatch metadata with a present BodyCompression table.
The omitted codec and method slots both default to zero in Message.fbs. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.Temporal.Metadata.Lz4

open Arrow V1.FlatBuffers
open V1 (FBTable)

/-- Signed descriptor pairs refer to the compressed body. The expected
codec defaults to LZ4_FRAME. An omitted wire slot always denotes zero,
so codec 1 (ZSTD) requires a stored byte. -/
structure BatchAt (limits : Limits) (s : KBytes) (record : RecordBatch) (length : Nat)
    (codecId : Nat := 0) where
  msg : MessageAt limits s 3 length
  shape : msg.payload.slots ≤ 5
  rows : ScalarField s msg.payload 0 8 record.rowCount
  signed : record.rowCount < 2^63
  budget : record.rowCount ≤ limits.rows
  nodeStart : Nat
  bufferStart : Nat
  nodeVector : VectorAt s msg.payload 1 16 8 nodeStart record.nodes.length
  bufferVector : VectorAt s msg.payload 2 16 8 bufferStart record.buffers.length
  compression : FBTable
  reference : RefField s msg.payload 3 (some compression.start)
  layout : TableAt s compression
  slots : compression.slots ≤ 2
  codec : ScalarField s compression 0 1 codecId
  method : ScalarField s compression 1 1 0
  variadic : EmptyVector s msg.payload 4 8
  nodes : List.Forall₂ (fun i node =>
    LongAt s (nodeStart + 16 * i) node.length ∧ LongAt s (nodeStart + 16 * i + 8) node.nullCount)
    (List.range record.nodes.length) record.nodes
  buffers : List.Forall₂ (fun i b =>
    LongAt s (bufferStart + 16 * i) b.offset ∧ LongAt s (bufferStart + 16 * i + 8) b.length)
    (List.range record.buffers.length) record.buffers

end Silmaril.Formats.Feather.V2.Temporal.Metadata.Lz4
