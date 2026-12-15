module

public import Silmaril.Formats.Arrow.RecursiveSchema.Batch.Semantics.Defs

/-! Buffer evidence shared by flat recursive V5 record proofs. -/

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Readback.Buffers

open Silmaril.Formats.Arrow (Buffer)
open Silmaril.Formats.Arrow.RecursiveSchema
open Batch (Carrier Cursor readBuffer)
open Batch.Semantics (Presence readPresence)

public structure Region (body : KBytes) (buffer : Buffer) (piece : KBytes) : Prop where
  width : buffer.length = piece.len
  wf : (Arrow.Body.sliceBuffer body buffer).wf = true
  bytes : (Arrow.Body.sliceBuffer body buffer).toList = piece.toList

@[expose] public def presence (bits : List (Option Unit)) : Presence :=
  ⟨Array.replicate bits.length true, (bits.map Option.isSome).toArray⟩

public inductive Available (a : Carrier) : Nat → Nat → List KBytes → Prop
  | endAt {i prev} (eq : i = a.header.bufferCount) : Available a i prev []
  | more {i prev b piece rest} (lt : i < a.header.bufferCount)
      (atBuffer : Wire.batchBuffer a.metadata a.header i = .ok b)
      (fits : b.Fits a.body.len prev) (region : Region a.body b piece)
      (tail : Available a (i + 1) (b.offset + b.length) rest) : Available a i prev (piece :: rest)

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Readback.Buffers
