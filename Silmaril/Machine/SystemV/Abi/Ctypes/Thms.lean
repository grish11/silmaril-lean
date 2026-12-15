module

public import Silmaril.Proofs.Machine.SystemV.Abi.Ctypes

public section
namespace Silmaril.Machine.SystemV.Abi

variable (k : CLayout.Kind) (ms : List ResolvedMember)

theorem recordLayout_shape :
    let o := (recordLayout k ms).object
    (o.size, o.align) = (recordGeometry k ms).field.toPair := by
  unfold recordLayout aggregate
  dsimp only
  split <;> rfl

theorem recordLayout_offsets :
    (recordLayout k ms).members.map (·.2.2) = (recordGeometry k ms).rows.map (·.span.start) := by
  have e := List.map_snd_zip (l₁ := ms) (l₂ := (recordGeometry k ms).rows) (by simp)
  simpa [recordLayout, Function.comp_def] using
    congrArg (List.map fun r : OffsetSet.Placement.Row => r.span.start) e

end Silmaril.Machine.SystemV.Abi
