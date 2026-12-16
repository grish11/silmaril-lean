module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Fill.Thms
meta import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Fill.Defs

/-! # Run the array loop and validate a fault after a backedge -/

namespace Silmaril.MLIRSSA.Ordered.Loops.Fill

open Silmaril.MLIR.MemRef (Word Buffer)
open Ordered.Examples (inputs)

private def snapshot (s : Buffer 4) : List Word := List.ofFn s.cell

private def observe (fault : Bool) (fuel : Nat) : String × List Word :=
  let m := model 4 (fun i => fault && i == 1)
  match drive (tick m (body 4)) fuel (start 7 (2 : Fin 4) ⟨fun _ => 0⟩) with
  | .inr (_, s) => ("suspended", snapshot s)
  | .inl (.inr (_, s)) => ("ok", snapshot s)
  | .inl (.inl (i, s)) => ("fault " ++ toString (i : Fin 4).val, snapshot s)

#guard observe false 0 == ("suspended", [0, 0, 0, 0])
#guard observe false 2 == ("suspended", [0, 7, 7, 0])
#guard observe false 3 == ("ok", [7, 7, 7, 0])
#guard observe true 3 == ("fault 1", [0, 7, 7, 0])

example (w : Word) (s : Buffer 4) :
    (interpretation (deterministic (model 4 (fun i => i == 1)))).interp (lower (code 4))
      (.unit, (inputs w (2 : Fin 4), s)) =
        {Sum.inl ((1 : Fin 4), put w 1 (put w 2 s))} := by
  apply lower_fault (fuel := 2)
  rfl

end Silmaril.MLIRSSA.Ordered.Loops.Fill
