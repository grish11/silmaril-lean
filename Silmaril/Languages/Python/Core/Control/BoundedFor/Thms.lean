module

public import Silmaril.Languages.Python.Core.Control.BoundedFor.Defs
import Silmaril.Proofs.Languages.Python.Core.Control.BoundedFor.Prefix

public section
namespace Silmaril.Languages.Python.Core.Control.BoundedFor

theorem runPrefix_resume {target atom test state error : Type} (ops : Operations target atom test state error)
    (first extra : Nat) (s reached : state) (initial next : Cursor target atom test)
    (live : runPrefix ops first s initial = (reached, .ok (some next))) :
    runPrefix ops (first + extra) s initial = runPrefix ops extra reached next :=
  Proofs.Core.Control.BoundedFor.resume ops first extra s reached initial next live

theorem unwind_after {target atom test : Type} (keep : Bool) (pending : List (Suite target atom test))
    (again next : Suite target atom test) (outer : List (Frame target atom test)) :
    unwind keep (pending.map Frame.after ++ .iteration again next :: outer) =
      some ⟨if keep then again else next, outer⟩ :=
  Proofs.Core.Control.BoundedFor.unwindAfter keep pending again next outer

theorem advance_exhausted {target atom test state error : Type} (ops : Operations target atom test state error)
    (s : state) (binding : target) (body exhausted next : Suite target atom test) (stack : List (Frame target atom test)) :
    advance ops s ⟨.each binding [] body exhausted next, stack⟩ = (s, .ok (some ⟨exhausted, .after next :: stack⟩)) := rfl

theorem advance_item {target atom test state error : Type} (ops : Operations target atom test state error)
    (s : state) (binding : target) (item : Int) (items : List Int) (body exhausted next : Suite target atom test)
    (stack : List (Frame target atom test)) :
    advance ops s ⟨.each binding (item :: items) body exhausted next, stack⟩ =
      (ops.bind s binding item, .ok (some ⟨body, .iteration (.each binding items body exhausted next) next :: stack⟩)) := rfl

/-- The iteration frame saves a new guard evaluation, not the old decision. -/
theorem advance_while_true {target atom test state error : Type}
    (ops : Operations target atom test state error) (s : state) (condition : test)
    (body exhausted next : Suite target atom test) (stack : List (Frame target atom test))
    (guard : ops.decide s condition = .ok true) :
    advance ops s ⟨.while_ condition body exhausted next, stack⟩ =
      (s, .ok (some ⟨body, .iteration (.while_ condition body exhausted next) next :: stack⟩)) := by
  simp [advance, guard]

theorem advance_while_false {target atom test state error : Type}
    (ops : Operations target atom test state error) (s : state) (condition : test)
    (body exhausted next : Suite target atom test) (stack : List (Frame target atom test))
    (guard : ops.decide s condition = .ok false) :
    advance ops s ⟨.while_ condition body exhausted next, stack⟩ =
      (s, .ok (some ⟨exhausted, .after next :: stack⟩)) := by
  simp [advance, guard]

theorem advance_while_error {target atom test state error : Type}
    (ops : Operations target atom test state error) (s : state) (condition : test)
    (body exhausted next : Suite target atom test) (stack : List (Frame target atom test)) (failure : error)
    (guard : ops.decide s condition = .error failure) :
    advance ops s ⟨.while_ condition body exhausted next, stack⟩ = (s, .error failure) := by
  simp [advance, guard]

end Silmaril.Languages.Python.Core.Control.BoundedFor
