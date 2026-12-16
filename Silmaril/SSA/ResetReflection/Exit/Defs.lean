module

public import Silmaril.SSA.ResetReflection.Thms
public import Silmaril.SSA.ResetReflection.Silent.Thms
public import Silmaril.SSA.ResourceLaws.Cell.Thms
public import Silmaril.SSA.ResetSimulation.Spin.Thms

/-! Two inhabited contracts on Neel Krishnaswami's standard model.
The action specification in both tests is exactly `Std.specs`. -/

@[expose] public section

namespace SSA.ResetReflection.Exit

open Ref SSA.Std Silmaril.SSA.FixIgnores.HeapExample

/-- The caller requires an empty local heap at return. Both flag values are allowed. -/
noncomputable def emptyExit {N : Type} [DecidableEq N] [Infinite N] : LTyR (model N) ctx label :=
  .arr flag .emp .none

end SSA.ResetReflection.Exit
