module

public import Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed.Compressed.Defs
public import Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed.Thms
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Date64.Mixed.Compressed.Record

/-! Exact reads conditional on independent compressed record evidence.
No inversion of arbitrary mixed fields or payloads is assumed. -/

public section

namespace Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed.Compressed

open Arrow

variable {limits : Limits} {sch msg body : KBytes} {ds : List Buffer}
  {c : Codec} {parts : List KBytes} {n : Nat}

/-- Both supported codecs recover the ordered parts and exact aligned
extent. The wire identifies the unpadded windows in the logical body. -/
theorem expanded (w : Expansion limits body ds c parts n)
    (compact : BodyCompression.Internal.compactSource 32 body = true) :
    expand limits c body.len body ds = .ok parts ∧
      let p := Writer.packBuffers 0 parts
      p.2.wf = true ∧ p.2.len = n ∧ Writer.PackedWire p.2.toList 0 parts p.1 :=
  Proofs.Formats.Feather.V2.Temporal.Date64.Mixed.Compressed.expanded w compact

/-- A successful probe commits to the entire selected result, including
any metadata, decompression, budget or column error. -/
theorem selected (h : readCodec limits.observation.ipc msg = .ok c) (prior : Nat) :
    readRecord limits sch msg body prior = readWith limits sch msg body prior c := by
  rw [readRecord, h]
  rfl

variable (w : RecordAt limits sch msg body)

/-- The present compression table determines the choice independently
of compactness, logical size and whole-day alignment. -/
theorem codec : readCodec limits.observation.ipc msg = .ok w.codec :=
  Proofs.Formats.Feather.V2.Temporal.Date64.Mixed.Compressed.codec w

/-- Exact schema, row count and ordered values in the same observation
relation as the uncompressed mixed reader. -/
theorem read_iff (prior : Nat) (out : Mixed.Result) :
    readRecord limits sch msg body prior = .ok out ↔ Fits w prior ∧
      out.schema = w.schema ∧ out.rowCount = w.batch.rowCount ∧
      List.Forall₂ Mixed.Observes w.values out.columns :=
  Proofs.Formats.Feather.V2.Temporal.Date64.Mixed.Compressed.read_iff w prior out

/-- Under the physical and codec bounds, acceptance requires exactly
the tree, aligned-byte and cumulative budgets and whole days only at
present DATE64 slots in the expanded buffers. -/
theorem accepted_iff (prior : Nat) :
    (∃ out, readRecord limits sch msg body prior = .ok out) ↔ Fits w prior ∧ Mixed.Aligned w.values :=
  Proofs.Formats.Feather.V2.Temporal.Date64.Mixed.Compressed.accepted_iff w prior

end Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed.Compressed
