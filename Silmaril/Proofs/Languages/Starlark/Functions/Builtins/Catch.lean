module

public import Silmaril.Languages.Starlark.Functions.Builtins.Catch.Operational.Defs

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins.Catch

open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Lists.Iteration (finishState restoreIterators)
open Silmaril.Languages.Starlark.Functions (Actual)
open Silmaril.Languages.Starlark.Functions.Builtins.Catch

theorem finishes_iff (input out : Outcome Value) : Finishes input out ↔ finish input = out := by
  constructor
  · intro h
    cases h with
    | returned => rfl
    | delivered text bounded => simp [finish, text, bounded]
    | tooLarge text large => simp [finish, text, Nat.not_le.mpr large]
    | propagated missing => simp [finish, missing]
  · rintro rfl
    cases input with
    | ok => exact .returned
    | error err state =>
      cases text : errorBytes? err with
      | none => simpa [finish, text] using (Finishes.propagated (state := state) text)
      | some bytes =>
        by_cases bounded : bytes.size ≤ sequenceSizeLimit
        · simpa [finish, text, bounded] using (Finishes.delivered (state := state) text bounded)
        · simpa [finish, text, bounded] using (Finishes.tooLarge (state := state) text (Nat.lt_of_not_ge bounded))

theorem run_eq_of_runs {calls : Value → State → Outcome Value → Prop} {callback : Value → Meaning Value}
    (sound : ∀ fn state out, calls fn state out → callback fn state = out)
    {actual : Actual} {state : State} {out : Outcome Value} (h : Runs calls actual state out) :
    run callback actual state = out := by
  cases h with
  | rejected invalid => simp [run, invalid]
  | called ready reached finished =>
    simpa only [run, ready, sound _ _ _ reached] using (finishes_iff ..).mp finished

theorem runs_of_run {calls : Value → State → Outcome Value → Prop} {callback : Value → Meaning Value}
    (complete : ∀ fn state, calls fn state (callback fn state)) (actual : Actual) (state : State) :
    Runs calls actual state (run callback actual state) := by
  cases ready : unpack actual with
  | error err => simpa [run, ready] using (Runs.rejected (callback := calls) (state := state) ready)
  | ok fn =>
    simp only [run, ready]
    exact .called ready (complete fn state) ((finishes_iff ..).mpr rfl)

theorem finish_retains (input : Outcome Value) : finishState (finish input) = finishState input := by
  cases input with
  | ok => rfl
  | error err state =>
    cases text : errorBytes? err with
    | none => simp [finish, text]
    | some bytes =>
      simp only [finish, text]
      split <;> rfl

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins.Catch
