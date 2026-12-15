module

public import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Zstd.Defs
import Silmaril.Proofs.Formats.Feather.V2.Temporal.MixedDay.Zstd.Frame
import Silmaril.Proofs.Formats.Feather.V2.Temporal.MixedDay.Zstd.Expansion
import Silmaril.Proofs.Formats.Feather.V2.Temporal.MixedDay.Zstd.Record

/-! Completeness for one delimited mixed BUFFER/ZSTD record. Compactness
is a guard on the actual body tree, separate from the wire evidence. -/

public section

namespace Silmaril.Formats.Feather.V2.Temporal.MixedDay.Zstd

open Arrow
open BodyCompression (ExpandedBuffer)

/-- Parsing an independent ZSTD header leaves the entire block suffix intact. -/
theorem header {bytes : List UInt8} {h : Compression.Zstd.Header}
    (w : Compression.Zstd.Format.HeaderWire bytes h) (rest : List UInt8) :
    Compression.Zstd.parseHeader (bytes ++ rest) = some (h, rest) :=
  Proofs.Formats.Feather.V2.Temporal.MixedDay.Zstd.header w rest

variable {limits : BodyCompression.Limits} {body : KBytes}
  {ds : List Buffer} {bs : List ExpandedBuffer}

/-- Recover the IPC buffer relation from the frame grammar and block chains. -/
theorem buffers (w : BodyAt limits body ds bs) : BodyCompression.BuffersWire limits body ds bs :=
  Proofs.Formats.Feather.V2.Temporal.MixedDay.Zstd.buffers w

/-- Native preflight and expansion preserve every plan and byte. The
logical body has the exact padded extent and ordered unpadded windows. -/
theorem expand (w : BodyAt limits body ds bs) (compact : BodyCompression.Internal.compactSource 32 body = true) :
    ∃ out, BodyCompression.readBuffers limits body.len body ds = .ok out ∧
      out.map (·.plan) = bs.map (·.plan) ∧ out.map (·.bytes.toList) = bs.map (·.bytes.toList) ∧
      out.map (·.bytes) = bs.map (piece body) ∧ (packed body bs).2.wf = true ∧
      (packed body bs).2.len = paddedSize bs ∧
      Writer.PackedWire (packed body bs).2.toList 0 (out.map (·.bytes)) (packed body bs).1 :=
  Proofs.Formats.Feather.V2.Temporal.MixedDay.Zstd.expand w compact

variable {schema : SchemaReader.Schema} {prior : Nat} {message : KBytes} {batch : MixedFlat.Timestamp.Batch}

/-- Read the ordered slots, charging rows and cells from the supplied prior. -/
theorem complete (w : RecordAt limits schema prior message body batch)
    (compact : BodyCompression.Internal.compactSource 32 body = true) :
    readRecord limits schema prior message body = .ok batch :=
  Proofs.Formats.Feather.V2.Temporal.MixedDay.Zstd.complete w compact

/-- Every nullable DAY position retains signed epoch days and nulls. -/
theorem day_at (w : RecordAt limits schema prior message body batch)
    (compact : BodyCompression.Internal.compactSource 32 body = true)
    {i : Nat} {name : String} (pos : schema.fields[i]? = some ⟨name, true, .date .day⟩) :
    MixedDay.DayRead limits.observation.ipc (packed body w.expanded).2 w.assignment.groups batch.columns i :=
  Proofs.Formats.Feather.V2.Temporal.MixedDay.Zstd.day_at w compact pos

end Silmaril.Formats.Feather.V2.Temporal.MixedDay.Zstd
