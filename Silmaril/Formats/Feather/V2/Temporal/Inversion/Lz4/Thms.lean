module

public import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Lz4.Defs
import Silmaril.Formats.Feather.V2.Temporal.Metadata.Lz4.Thms
import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Lz4.Thms
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Inversion.Lz4.Record

/-! Exact acceptance of one delimited BUFFER/LZ4_FRAME mixed record.
A compressed buffer has one frame with at most one independent data
block and no dictionary ID. The file reader converse is separate. -/

public section

namespace Silmaril.Formats.Feather.V2.Temporal.Inversion.Lz4

open Arrow

/-- The compression table must be present. Each scalar can default to
zero or store zero. The witness recovers every signed node and buffer
pair. The only additional gates are schema width and vector arities. -/
theorem metadata_iff {ipc : Limits} {fields : List Field} {s : KBytes} {rec : RecordBatch} {len : Nat} :
    BodyCompression.readLz4Metadata ipc fields s = .ok ⟨rec, len⟩ ↔
      Nonempty (Metadata.Lz4.BatchAt ipc s rec len) ∧ fields.length ≤ ipc.fields ∧
        rec.nodes.length = fields.length ∧ rec.buffers.length = (fields.map fun f => f.type.bufferCount).sum :=
  ⟨Proofs.Formats.Feather.V2.Temporal.Inversion.Lz4.metadata,
    fun ⟨⟨w⟩, width, nodes, arity⟩ => Metadata.Lz4.read_metadata w width nodes arity⟩

open BodyCompression.Lz4Frame (Expanded BodyWire)

variable {codec : BodyCompression.Lz4Frame.Limits} {body : KBytes}

/-- Recover the ordered empty, IPC -1 or framed buffer witnesses for
the actual output, together with the source representation check. -/
theorem expanded {len : Nat} {ds : List Buffer} {out : List Expanded}
    (h : BodyCompression.Lz4Frame.readBody codec len body ds = .ok out) :
    BodyWire codec len body ds out ∧ BodyCompression.Internal.compactSource 32 body = true :=
  Proofs.Formats.Feather.V2.Temporal.Inversion.Lz4.expanded h

/-- Exact positional record semantics at the supplied schema and prior
row count. Compactness is derived from a read and required separately
from the independent byte witness for the reverse direction. -/
theorem record_iff {limits : ObservationLimits} {schema : SchemaReader.Schema} {prior : Nat}
    {msg : KBytes} {batch : MixedFlat.Timestamp.Batch} :
    MixedDay.Lz4.readRecord limits codec schema prior msg body = .ok batch ↔
      Nonempty (MixedDay.Lz4.RecordAt limits codec schema prior msg body batch) ∧
        BodyCompression.Internal.compactSource 32 body = true :=
  ⟨Proofs.Formats.Feather.V2.Temporal.Inversion.Lz4.record,
    fun ⟨⟨w⟩, compact⟩ => MixedDay.Lz4.complete w compact⟩

end Silmaril.Formats.Feather.V2.Temporal.Inversion.Lz4
