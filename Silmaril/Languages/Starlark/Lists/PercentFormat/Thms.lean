module

public import Silmaril.Languages.Starlark.Lists.PercentFormat.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Lists.PercentFormat

public section

namespace Silmaril.Languages.Starlark.Lists

theorem percentFormats_iff (heap : Heap) (template : Array UInt8) (rhs : Value) (out : Except Error Value) :
    PercentFormats heap template rhs out ↔ percentQuery heap template rhs = out :=
  Proofs.Languages.Starlark.Lists.percentFormats_iff heap template rhs out

/-- Interpolation leaves the entire store reached by its operands intact. -/
theorem percentAt_eq_of_formats {template : Array UInt8} {rhs : Value} {out : Except Error Value}
    (state : State) (ran : PercentFormats state.heap template rhs out) :
    percentAt template rhs state = fromExcept out state := by
  rw [percentAt, (percentFormats_iff ..).mp ran]

end Silmaril.Languages.Starlark.Lists
