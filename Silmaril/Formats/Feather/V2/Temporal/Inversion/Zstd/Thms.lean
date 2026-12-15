module

public import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Zstd.Defs
import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Zstd.Thms
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Inversion.Zstd.Expansion
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Inversion.Zstd.Record

/-! Exact acceptance for one delimited mixed IPC V5 BUFFER/ZSTD record.
Framed descriptors each contain one bounded dictionary-free standard
frame, with raw, RLE or compressed blocks and the exact trailer. -/

public section

namespace Silmaril.Formats.Feather.V2.Temporal.Inversion.Zstd

open Arrow

/-- ZSTD must be stored as 1. An omitted codec denotes LZ4_FRAME.
The BUFFER method may default to zero or store zero. -/
theorem metadata_iff {ipc : Limits} {fields : List Field} {s : KBytes} {rec : RecordBatch} {len : Nat} :
    BodyCompression.readMetadata ipc fields s = .ok ⟨rec, len⟩ ↔
      Nonempty (Metadata.Lz4.BatchAt ipc s rec len 1) ∧ fields.length ≤ ipc.fields ∧
        rec.nodes.length = fields.length ∧ rec.buffers.length = (fields.map fun f => f.type.bufferCount).sum :=
  Proofs.Formats.Feather.V2.Temporal.Inversion.Zstd.metadata_iff

open BodyCompression (BufferPlan ExpandedBuffer)
open BodyCompression.Internal (wireCharge)

variable {limits : BodyCompression.Limits} {body : KBytes}

/-- Only framed payloads contribute to the compressed byte count.
The per-buffer cap also charges the expanded length in every mode. -/
theorem measure_iff {plans : List BufferPlan} {n : Nat} :
    BodyCompression.Internal.measureBufferBytes limits plans = .ok n ↔
      (∀ p ∈ plans, wireCharge p + p.expandedLength ≤ limits.bufferBytes) ∧
        n = (plans.map wireCharge).sum ∧ n ≤ limits.compressedBytes :=
  ⟨Proofs.Formats.Feather.V2.Temporal.Inversion.Zstd.measured,
    fun ⟨perBuffer, eq, bound⟩ => eq ▸ BodyCompression.Internal.measureBufferBytes_complete perBuffer (eq ▸ bound)⟩

/-- Recover the original ordered descriptors, empty and IPC -1 cases,
frame grammars and preflight work bounds for the native expansion. -/
theorem expanded {len : Nat} {ds : List Buffer} {out : List ExpandedBuffer}
    (h : BodyCompression.readBuffers limits len body ds = .ok out) :
    len = body.len ∧ MixedDay.Zstd.BodyAt limits body ds out ∧
      BodyCompression.Internal.compactSource 32 body = true :=
  Proofs.Formats.Feather.V2.Temporal.Inversion.Zstd.expanded h

/-- Both directions use the original schema, limits, prior rows and
physical body. Compactness concerns that body's tree representation. -/
theorem record_iff {schema : SchemaReader.Schema} {prior : Nat}
    {msg : KBytes} {batch : MixedFlat.Timestamp.Batch} :
    MixedDay.Zstd.readRecord limits schema prior msg body = .ok batch ↔
      Nonempty (MixedDay.Zstd.RecordAt limits schema prior msg body batch) ∧
        BodyCompression.Internal.compactSource 32 body = true :=
  ⟨Proofs.Formats.Feather.V2.Temporal.Inversion.Zstd.record,
    fun ⟨⟨w⟩, compact⟩ => MixedDay.Zstd.complete w compact⟩

end Silmaril.Formats.Feather.V2.Temporal.Inversion.Zstd
