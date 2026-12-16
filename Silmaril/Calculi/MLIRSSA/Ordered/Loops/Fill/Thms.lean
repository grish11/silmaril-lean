module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Fill.Defs
import Silmaril.Proofs.Calculi.MLIRSSA.Ordered.Loops.Fill.Proof

/-! # Exact array contents on successful and exceptional exits -/

public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Fill

open Silmaril.MLIR.MemRef (Word Buffer)
open Ordered.Examples (inputs storeArgs)

variable {n : Nat} (w : Word)

theorem tick_eq (i : Fin n) (s : Buffer n) (fail : Fin n → Bool) :
    tick (model n fail) (body n) (start w i s) =
      if fail i then .inl (.inl (i, put w i s))
      else if i.val = 0 then .inl (.inr (start w (previous i) (put w i s)))
      else .inr (start w (previous i) (put w i s)) :=
  Proofs.tick_eq w i s fail

/-- At most `i + 1` activations fill cells zero through `i`,
preserving the rest of the array. -/
theorem drive_fill (i : Fin (n + 1)) (s : Buffer (n + 1)) :
    drive (tick (clean _) (body _)) (i.val + 1) (start w i s) =
      .inl (.inr (start w 0 (filled w i s))) :=
  Proofs.drive_fill w i s

theorem run_fill (i : Fin (n + 1)) (s : Buffer (n + 1)) :
    run (deterministic (clean _)) (code _) (inputs w i) s = {Sum.inr (.nil, filled w i s)} := by
  exact feedback_of_drive (clean _) (body _) (storeArgs _) (.yield .nil) (inputs w i) s (drive_fill w i s)

/-- The generated iterative term has exactly one result, with the same
pointwise buffer specification, even though the MLIR loop yields nothing. -/
theorem lower_fill (i : Fin (n + 1)) (s : Buffer (n + 1)) :
    (interpretation (deterministic (clean _))).interp (lower (code _)) (.unit, (inputs w i, s)) =
      {Sum.inr (.nil, filled w i s)} :=
  (lower_correct _ _ _ _).trans (run_fill w i s)

/-- Any finite fault witness propagates its precise index and committed
buffer through the compiled feedback. -/
theorem lower_fault (i failed : Fin n) (s final : Buffer n) (fail : Fin n → Bool) {fuel : Nat}
    (h : drive (tick (model n fail) (body n)) fuel (start w i s) = .inl (.inl (failed, final))) :
    (interpretation (deterministic (model n fail))).interp (lower (code n)) (.unit, (inputs w i, s)) =
      {Sum.inl (failed, final)} :=
  (lower_correct _ _ _ _).trans
    (feedback_of_drive (model n fail) (body n) (storeArgs n) (.yield .nil) (inputs w i) s h)

end Silmaril.MLIRSSA.Ordered.Loops.Fill
