module

/-! An explicit small-step continuation for a closed sequence of integer items.
The client supplies the binding, scalar effects, and guard observations. -/

@[expose] public section
namespace Silmaril.Languages.Python.Core.Control.BoundedFor

inductive Suite (target atom test : Type) where
  | done
  | step (action : atom) (next : Suite target atom test)
  | choose (condition : test) (yes no next : Suite target atom test)
  | each (binding : target) (items : List Int) (body otherwise next : Suite target atom test)
  | break_
  | continue_

inductive Frame (target atom test : Type) where
  | after (next : Suite target atom test)
  | iteration (binding : target) (items : List Int) (body otherwise next : Suite target atom test)

structure Cursor (target atom test : Type) where
  current : Suite target atom test
  stack : List (Frame target atom test) := []

def unwind {target atom test : Type} (keep : Bool) :
    List (Frame target atom test) → Option (Cursor target atom test)
  | [] => none
  | .after _ :: rest => unwind keep rest
  | .iteration binding items body otherwise next :: rest =>
    some ⟨if keep then .each binding items body otherwise next else next, rest⟩

structure Operations (target atom test state error : Type) where
  bind : state → target → Int → state
  perform : state → atom → Except error state
  decide : state → test → Except error Bool
  invalidExit : error

/-- One transition, with no speculative evaluation and no rollback. Clients
choose how to expose live prefixes; a completed result has no next cursor. -/
def advance {target atom test state error : Type} (ops : Operations target atom test state error)
    (s : state) (cursor : Cursor target atom test) : state × Except error (Option (Cursor target atom test)) :=
  let proceed := fun where_ stack => (s, .ok (some ⟨where_, stack⟩))
  match cursor.current, cursor.stack with
  | .done, [] => (s, .ok none)
  | .done, .after next :: rest => proceed next rest
  | .done, .iteration binding items body otherwise next :: rest =>
    proceed (.each binding items body otherwise next) rest
  | .step action next, stack =>
    match ops.perform s action with
    | .ok reached => (reached, .ok (some ⟨next, stack⟩))
    | .error failure => (s, .error failure)
  | .choose condition yes no next, stack =>
    match ops.decide s condition with
    | .ok decision => proceed (if decision then yes else no) (.after next :: stack)
    | .error failure => (s, .error failure)
  | .each _ [] _ otherwise next, stack => proceed otherwise (.after next :: stack)
  | .each binding (value :: items) body otherwise next, stack =>
    (ops.bind s binding value, .ok (some ⟨body, .iteration binding items body otherwise next :: stack⟩))
  | .break_, stack => (s, (unwind false stack).elim (.error ops.invalidExit) (fun c => .ok (some c)))
  | .continue_, stack => (s, (unwind true stack).elim (.error ops.invalidExit) (fun c => .ok (some c)))

/-- Fuel counts only reached steps. A live cursor is not a completion. -/
def runPrefix {target atom test state error : Type} (ops : Operations target atom test state error) :
    Nat → state → Cursor target atom test → state × Except error (Option (Cursor target atom test))
  | 0, state, cursor => (state, .ok (some cursor))
  | fuel + 1, state, cursor =>
    match advance ops state cursor with
    | (reached, .ok (some next)) => runPrefix ops fuel reached next
    | terminal => terminal

end Silmaril.Languages.Python.Core.Control.BoundedFor
