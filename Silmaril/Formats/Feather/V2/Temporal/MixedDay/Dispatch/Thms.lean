module

public import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Dispatch.Defs
import Silmaril.Proofs.Formats.Feather.V2.Temporal.MixedDay.Dispatch.Record

public section

namespace Silmaril.Formats.Feather.V2.Temporal.MixedDay.Dispatch

open Arrow

variable {limits : Dispatch.Limits} {schema : SchemaReader.Schema} {prior : Nat}
  {msg body : KBytes} {t : MixedFlat.Timestamp.Batch} {c : Codec}

/-- The independent record determines the probe uniquely, without
any representation hypothesis on the body. -/
theorem codec (w : RecordAt limits schema prior msg body t c) :
    readCodec limits.observation.ipc msg = .ok c :=
  Proofs.Formats.Feather.V2.Temporal.MixedDay.Dispatch.codec w

/-- Selection commits to the full result, including any error. -/
theorem selected (h : readCodec limits.observation.ipc msg = .ok c) :
    readRecord limits schema prior msg body = readWith limits schema prior msg body c := by
  rw [readRecord, h]
  rfl

/-- Exact acceptance in the original windows, at the supplied schema
and prior row count. Only compressed records pay the tree check. -/
theorem record_iff :
    readRecord limits schema prior msg body = .ok t ↔
      ∃ c, RecordAt limits schema prior msg body t c ∧ c.Fits body :=
  Proofs.Formats.Feather.V2.Temporal.MixedDay.Dispatch.record_iff

end Silmaril.Formats.Feather.V2.Temporal.MixedDay.Dispatch
