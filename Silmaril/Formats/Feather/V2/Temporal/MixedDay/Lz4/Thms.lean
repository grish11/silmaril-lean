module

public import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Lz4.Defs
import Silmaril.Proofs.Formats.Feather.V2.Temporal.MixedDay.Lz4.Expansion
import Silmaril.Proofs.Formats.Feather.V2.Temporal.MixedDay.Lz4.Record

/-! Checked decompression and mixed column readback for one delimited
RecordBatch. Compactness bounds the source tree as required by the
existing LZ4 reader. It is separate from the byte-level relation. -/

public section

namespace Silmaril.Formats.Feather.V2.Temporal.MixedDay.Lz4

open Arrow
open BodyCompression.Lz4Frame (Expanded BodyWire)

variable {codec : BodyCompression.Lz4Frame.Limits} {body : KBytes}

/-- Decode every buffer with its original plan (including the signed
prefix) and exact logical bytes. PackedWire identifies each unpadded
logical window at its new aligned offset, in the same order. -/
theorem expand {declared : Nat} {wires : List Buffer} {bs : List Expanded}
    (wire : BodyWire codec declared body wires bs)
    (compact : BodyCompression.Internal.compactSource 32 body = true) :
    ∃ out, BodyCompression.Lz4Frame.readBody codec declared body wires = .ok out ∧
      out.map (·.plan) = bs.map (·.plan) ∧ out.map (·.bytes.toList) = bs.map (·.bytes.toList) ∧
      out.map (·.bytes) = bs.map (piece body) ∧ (packed body bs).2.wf = true ∧
      Writer.PackedWire (packed body bs).2.toList 0 (out.map (·.bytes)) (packed body bs).1 :=
  Proofs.Formats.Feather.V2.Temporal.MixedDay.Lz4.expand wire compact

/-- The signed length plans determine the exact aligned logical body
extent. Padding is outside the individual descriptor lengths. -/
theorem packed_length {declared : Nat} {wires : List Buffer} {bs : List Expanded}
    (wire : BodyWire codec declared body wires bs)
    (compact : BodyCompression.Internal.compactSource 32 body = true) :
    (packed body bs).2.len = paddedSize bs :=
  Proofs.Formats.Feather.V2.Temporal.MixedDay.Lz4.packed_length wire compact

variable {limits : ObservationLimits} {schema : SchemaReader.Schema} {prior : Nat}
  {message : KBytes} {batch : MixedFlat.Timestamp.Batch}

/-- Read the exact ordered slots from independent metadata, frame and
column witnesses, with cumulative budgets charged from prior rows. -/
theorem complete (w : RecordAt limits codec schema prior message body batch)
    (compact : BodyCompression.Internal.compactSource 32 body = true) :
    readRecord limits codec schema prior message body = .ok batch :=
  Proofs.Formats.Feather.V2.Temporal.MixedDay.Lz4.complete w compact

/-- Native DATE decoding on the expanded buffers agrees with the signed
epoch days and nulls at each logical DAY position. -/
theorem day_at (w : RecordAt limits codec schema prior message body batch)
    (compact : BodyCompression.Internal.compactSource 32 body = true)
    {i : Nat} {name : String} (pos : schema.fields[i]? = some ⟨name, true, .date .day⟩) :
    MixedDay.DayRead limits.ipc (packed body w.expanded).2 w.assignment.groups batch.columns i :=
  Proofs.Formats.Feather.V2.Temporal.MixedDay.Lz4.day_at w compact pos

end Silmaril.Formats.Feather.V2.Temporal.MixedDay.Lz4
