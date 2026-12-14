module

public import Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Readback.Projection.Thms
public import Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Projection.Examples
import Silmaril.Formats.Parquet.FlatProjection.Events.Thms
import all Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Projection.Examples
import all Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable.Examples
import all Silmaril.Formats.Arrow.Metadata.Defs
import all Silmaril.Formats.Arrow.MixedFlat.Defs

public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.OrderedInt32.Examples

open FlatProjection.Events.ToIpc

/-- Two optional fields in request order. Only the null positions distinguish
their slots. The GZIP leaf at ordinal 1 is not requested. -/
@[expose] def zyBatches : Arrow.MixedFlat.Timestamp.Stream :=
  ⟨[⟨"z", true, .int32⟩, ⟨"y", true, .int32⟩],
    [⟨2, [.int32 [none, some 5], .int32 [some 5, none]]⟩]⟩

/-- The unchanged projection converts and reads back under default limits,
with rows (null, 5) then (5, null). -/
theorem zyIpc :
    ∃ wire, convert {} {} source #[2, 0] = .ok wire ∧
      Arrow.MixedFlat.Timestamp.read {} wire = .ok zyBatches := by
  have eos : (zy.trace {}).termination = .eos := by
    have eq := zyEquivalent.2.2
    rw [FlatProjection.Events.readAll_opened opened] at eq
    change Except.ok (zy.trace {}).collect = Except.ok zyProjection.trace.collect at eq
    have term := congrArg Arrow.Events.Observation.termination (Except.ok.inj eq)
    simpa only [Arrow.Events.Trace.collect, FlatProjection.Events.Int32Projection.trace] using term
  have reference : zyProjection.ipcStream = zyBatches := rfl
  have admitted : (Arrow.MixedFlat.Timestamp.Writer.emit {} zyBatches).toOption.isSome := by decide +kernel
  cases emitted : Arrow.MixedFlat.Timestamp.Writer.emit {} zyBatches with
  | error _ => simp [emitted, Except.toOption] at admitted
  | ok wire =>
    have written : convert {} {} source #[2, 0] = .ok wire := by
      rw [convert_int32_eos opened (by decide) zyProjection eos, reference, emitted]
      rfl
    have native := (convert_readback_int32_projection opened (by decide) zyProjection written).2.1
    exact ⟨wire, written, reference ▸ native⟩

end Silmaril.Formats.Parquet.FlatColumn.Expanded.OrderedInt32.Examples
