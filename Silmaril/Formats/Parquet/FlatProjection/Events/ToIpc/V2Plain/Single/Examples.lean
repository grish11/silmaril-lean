module

public import Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Single.Thms
public import Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Collect.Examples
import all Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Examples

public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.OrderedInt32.GroupExamples

open FlatProjection.Events (singleInt32Schema singleInt32Trace singleInt32_equivalent_iff)

/-- Footer ordinal 1 is the entire projection. The actual stream has two
batches. Its independent one-batch counterpart retains both boundary nulls. -/
theorem onlyYEquivalent :
    let reference := singleInt32Trace "y" true [some 5, none, none, some 5]
    (onlyY.trace {}).batches.length = 2 ∧ reference.batches.length = 1 ∧
      Arrow.Events.EventStream.Equivalent (FlatProjection.Events.readAll {} source #[1])
        (.ok ⟨singleInt32Schema "y" true, reference⟩) := by
  obtain ⟨read, eos, _, batches⟩ := onlyYStream
  have count := congrArg List.length batches
  simp only [FlatProjection.Events.ToIpc.observation, List.length_map, List.length_cons, List.length_nil] at count
  refine ⟨count, rfl, ?_⟩
  have collected := onlyYCollected
  rw [read] at collected ⊢
  apply (singleInt32_equivalent_iff (i := ⟨0, by decide⟩) rfl rfl).mpr
  exact ⟨eos, congrArg Prod.snd (Except.ok.inj collected)⟩

end Silmaril.Formats.Parquet.FlatColumn.Expanded.OrderedInt32.GroupExamples
