module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Boundary.Thms
public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Fill.Checks
public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Exits.Thms

/-! # Clients of the cyclic translation validation API -/

namespace Silmaril.MLIRSSA.Ordered.Loops

open Silmaril.MLIR.MemRef (Buffer Word)
open Ordered.Examples (inputs)

example {n : Nat} (w : Word) (i : Fin (n + 1)) (s : Buffer (n + 1)) :
    (interpretation (deterministic (Fill.clean _))).interpL (Exits.tree (Fill.code _)).tr
      (.unit, (inputs w i, s)) = {Sum.inr (.nil, Fill.filled w i s)} := by
  erw [Exits.tree_value, Fill.run_fill, Set.image_singleton]
  rfl

open Boundary

example : ¬ InfiniteTrace (backedge (activation model (run model (body false)))) initial :=
  fun h => Bool.false_ne_true ((productive _).mp h)

example : InfiniteTrace (backedge (activation model (run model (body true)))) initial :=
  (productive _).mpr rfl

end Silmaril.MLIRSSA.Ordered.Loops
