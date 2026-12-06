module

public import Silmaril.Languages.Python.Core.Control.BoundedFor.Defs

public section
namespace Silmaril.Languages.Python.Proofs.Core.Control.BoundedFor

open Silmaril.Languages.Python.Core.Control.BoundedFor

/-- A live transition consumes one step; resuming the cursor appends fuel
without restaging guards, actions or the target assignment. -/
theorem resume {target atom test state error : Type} (ops : Operations target atom test state error)
    (first extra : Nat) (s reached : state) (initial next : Cursor target atom test)
    (live : runPrefix ops first s initial = (reached, .ok (some next))) :
    runPrefix ops (first + extra) s initial = runPrefix ops extra reached next := by
  induction first generalizing s initial with
  | zero =>
    simp [runPrefix] at live
    obtain ⟨rfl, rfl⟩ := live
    rw [Nat.zero_add]
  | succ first ih =>
    rcases step : advance ops s initial with ⟨current, result⟩
    cases result with
    | error error => simp [runPrefix, step] at live
    | ok result =>
      cases result with
      | none => simp [runPrefix, step] at live
      | some currentCursor =>
        rw [runPrefix, step] at live
        rw [Nat.succ_add, runPrefix, step]
        exact ih _ _ live

/-- Condition arms above a loop are abandoned; frames below the first
iteration frame are untouched. In particular an inner exit does not unwind
the outer loop or accidentally run the inner exhaustion suite. -/
theorem unwindAfter {target atom test : Type} (keep : Bool) (pending : List (Suite target atom test))
    (binding : target) (items : List Int) (body exhausted next : Suite target atom test)
    (outer : List (Frame target atom test)) :
    unwind keep (pending.map Frame.after ++ .iteration binding items body exhausted next :: outer) =
      some ⟨if keep then .each binding items body exhausted next else next, outer⟩ := by
  induction pending with
  | nil => rfl
  | cons statement rest ih => exact ih

end Silmaril.Languages.Python.Proofs.Core.Control.BoundedFor
