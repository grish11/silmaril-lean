module

public import Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Collect.Thms
public import Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Examples
import all Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Examples

public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.OrderedInt32.GroupExamples

open FlatProjection.Events.ToIpc

/-- The two nulls on opposite sides of the group boundary are both present
as rows of the actual collection. Footer ordinal 1 is output position 0. -/
theorem onlyYCollected :
    (FlatProjection.Events.readAll {} source #[1]).collect.map
      (fun obs => (obs.termination, collectedColumn? obs.table 0)) =
        .ok (.eos, some (.int32 [some 5, none, none, some 5])) := by
  obtain ⟨read, eos, _, batches⟩ := onlyYStream
  have parts := congrArg (List.map Prod.snd) batches
  have projection := collectedColumn_int32 (trace := onlyY.trace {}) (i := ⟨0, by decide⟩)
    (nullable := true) (parts := [[some 5, none], [none, some 5]]) rfl
    (by simpa only [List.map_map, Function.comp_def, List.map_cons, List.map_nil] using parts)
  rw [read]
  simp only [Arrow.Events.EventStream.collect, Except.map, Arrow.Events.Trace.collect]
  exact congrArg Except.ok (congrArg₂ Prod.mk eos projection)

end Silmaril.Formats.Parquet.FlatColumn.Expanded.OrderedInt32.GroupExamples
