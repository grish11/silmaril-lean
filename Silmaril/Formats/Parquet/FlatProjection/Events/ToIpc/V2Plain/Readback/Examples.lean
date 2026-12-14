module

public import Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Readback.Thms
public import Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Examples
import Silmaril.Formats.Arrow.MixedFlat.Timestamp.Writer.Thms
import all Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Examples
import all Silmaril.Formats.Arrow.Metadata.Defs
import all Silmaril.Formats.Arrow.MixedFlat.Defs

public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.OrderedInt32.GroupExamples

open FlatProjection.Events.ToIpc

/-- Footer ordinal 1 at projection position 0. The nulls straddle the batch boundary. -/
@[expose] def yBatches : Arrow.MixedFlat.Timestamp.Stream :=
  ⟨[⟨"y", true, .int32⟩], [⟨2, [.int32 [some 5, none]]⟩, ⟨2, [.int32 [none, some 5]]⟩]⟩

/-- At width one the independently witnessed projection determines both complete batches. -/
private theorem yObservation : observation (onlyY.trace {}) = yBatches := by
  obtain ⟨_, _, _, parts⟩ := onlyYStream
  let restore (p : Nat × Option Arrow.MixedFlat.Timestamp.Column) : Arrow.MixedFlat.Timestamp.Batch :=
    ⟨p.1, p.2.toList⟩
  have recover (b : Silmaril.Relational.Scan.Columns onlyY.schema FlatProjection.Events.Cell) :
      restore ((batchInput b).rowCount, (batchInput b).columns[0]?) = batchInput b := rfl
  have batches := congrArg (List.map restore) parts
  simp only [observation, List.map_map, Function.comp_def, recover] at batches
  exact congrArg (Arrow.MixedFlat.Timestamp.Stream.mk (fields onlyY.schema)) batches

/-- The real converter emits IPC bytes under default limits, and the native
reader recovers both original records in order. No success premise is needed. -/
theorem onlyYIpc :
    ∃ wire, convert {} {} source #[1] = .ok wire ∧
      Arrow.MixedFlat.Timestamp.read {} wire = .ok yBatches := by
  have admitted : (Arrow.MixedFlat.Timestamp.Writer.emit {} yBatches).toOption.isSome := by decide +kernel
  cases emitted : Arrow.MixedFlat.Timestamp.Writer.emit {} yBatches with
  | error _ => simp [emitted, Except.toOption] at admitted
  | ok wire =>
    obtain ⟨read, eos, _⟩ := onlyYStream
    refine ⟨wire, ?_, Arrow.MixedFlat.Timestamp.Writer.emit_readback emitted⟩
    rw [convert_eos read eos, yObservation, emitted]
    rfl

end Silmaril.Formats.Parquet.FlatColumn.Expanded.OrderedInt32.GroupExamples
