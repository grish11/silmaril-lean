module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Readback.Buffers.Defs
public import Silmaril.Formats.Arrow.Writer.Defs
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Readback.Layout
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Readback.Metadata
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Readback.Payload

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Readback.Buffers

open Silmaril.Formats.Arrow (Buffer)
open Silmaril.Formats.Arrow.RecursiveSchema
open Batch (Carrier Cursor readBuffer)
open Batch.Semantics (Presence readPresence)
open Arrow.Writer (PackedWire)
open Arrow.RecursiveSchema.Wire (batchHeaderFor batchNode batchBuffer)

variable {body : KBytes} {v : Arrow.Buffer}
variable {a : Carrier} {pieces : List KBytes} {k : Cursor}

/-- The recursive reader indexes the same original node and buffer vectors. -/
public theorem indexed_metadata {ipc : Arrow.Limits} {m : KBytes} {r : Arrow.RecordBatch} {n : Nat}
    (read : Arrow.readMessage ipc m = .ok ⟨.recordBatch r, n⟩) :
    ∃ h, batchHeaderFor 3 ipc m = .ok h ∧ h.rowCount = r.rowCount ∧ h.bodyLength = n ∧
      h.nodeCount = r.nodes.length ∧ h.bufferCount = r.buffers.length ∧
      (∀ i (hi : i < r.nodes.length), batchNode m h i = .ok r.nodes[i]) ∧
      (∀ i (hi : i < r.buffers.length), batchBuffer m h i = .ok r.buffers[i]) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Readback.indexed_metadata read

/-- The validity bitmap recovers the original mask, including a zero-length mask. -/
public theorem bitmap {bits : List (Option Unit)} (region : Region body v (Arrow.Writer.emitBitmap bits))
    (i : Nat) (nullable : Bool) (allowed : nullable = false → ∀ x ∈ bits, x.isSome = true) :
    readPresence body i ⟨bits.length, bits.countP Option.isNone⟩ v nullable (Array.replicate bits.length true) =
      .ok (presence bits) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Readback.bitmap region i nullable allowed

/-- A packed suffix supplies each buffer at its original index. -/
public theorem available (wf : a.body.wf = true) {i prev start : Nat} {bs : List Arrow.Buffer}
    (count : i + bs.length = a.header.bufferCount)
    (atBuffer : ∀ j (h : j < bs.length), Wire.batchBuffer a.metadata a.header (i + j) = .ok bs[j])
    (ordered : Arrow.BuffersFit a.body.len prev bs) (packed : PackedWire a.body.toList start pieces bs) :
    Available a i prev pieces :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Readback.available wf count atBuffer ordered packed

/-- Reading one checked buffer preserves the evidence for the remaining suffix. -/
public theorem buffer {piece : KBytes} (ready : Available a k.bufferIndex k.previousEnd (piece :: pieces)) :
    ∃ b, readBuffer a k = .ok b ∧ Region a.body b.val piece ∧
      Available a (k.afterBuffer b.val).bufferIndex (k.afterBuffer b.val).previousEnd pieces :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Readback.buffer ready

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Readback.Buffers
