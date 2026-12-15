module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody.Defs

public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody

open Wasm.Validation

/-- Numeric assignment targets and callee inputs are integers. Widths may differ
between slots and between arguments. Function indices are absolute. -/
structure IntegerInputs (C : Context) : Prop where
  localInt : ∀ (k : Nat) u, C.locals[k]? = some ⟨.set, Ty.num u⟩ → ∃ t, u = .int t
  paramInt : ∀ (j : Nat) d ps rs, C.funcs[j]? = some d → funcOfDef? d = some (ps, rs) →
    ∀ v ∈ ps.toList, ∃ t, v = Ty.num (.int t)

end Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody
