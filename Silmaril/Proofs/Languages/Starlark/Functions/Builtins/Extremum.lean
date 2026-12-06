module

public import Silmaril.Languages.Starlark.Functions.Builtins.Extremum.Operational.Defs
import Silmaril.Languages.Starlark.Lists.Comparison.Thms
import Silmaril.Languages.Starlark.Lists.Iteration.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins

open Silmaril.Languages.Starlark.Functions (Actual)
open Silmaril.Languages.Starlark.Functions.Builtins
open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Lists.Iteration

variable {kind : ExtremumKind} {calls : Value → State → Outcome Value → Prop} {key : Value → Meaning Value}

private theorem chooses_iff (kind : ExtremumKind) (heap : Heap) (new : Candidate) (best : Option Candidate)
    (out : Except Error Candidate) : ChoosesExtremum kind heap new best out ↔ chooseExtremum kind heap new best = out := by
  constructor
  · intro ran
    cases ran with
    | first => rfl
    | better compared | keep compared | fault compared =>
      simp only [chooseExtremum, bind, Except.bind, (Comparison.orderedAt_iff ..).mp compared]
      all_goals rfl
  · intro ran
    subst out
    cases best with
    | none => exact .first
    | some selected =>
      simp only [chooseExtremum, bind, Except.bind]
      cases compared : Comparison.orderedAt heap kind.order Comparison.defaultDepth new.2 selected.2 with
      | error => exact .fault ((Comparison.orderedAt_iff ..).mpr compared)
      | ok improved =>
        cases improved
        · exact .keep ((Comparison.orderedAt_iff ..).mpr compared)
        · exact .better ((Comparison.orderedAt_iff ..).mpr compared)

theorem scansExtremum_iff (agree : ∀ v s o, calls v s o ↔ key v s = o)
    (fuel : Nat) (cursor : Cursor) (best : Option Candidate) (s : State) (out : Outcome Value) :
    ScansExtremum kind calls fuel cursor best s out ↔ scanExtremum kind key fuel cursor best s = out := by
  constructor
  · intro ran
    induction ran with
    | @spent cursor _ _ remaining =>
      have notEnd : cursor.exhausted = false := by
        cases h : cursor.exhausted
        · rfl
        · exact (remaining ((cursor_exhausted_iff cursor).mp h)).elim
      simp only [scanExtremum, notEnd]; rfl
    | exactEnd exhausted => simp only [scanExtremum, (cursor_exhausted_iff _).mpr exhausted, ite_true]
    | exhausted exhausted => simp only [scanExtremum, exhausted]
    | keyFault advance failed => simp only [scanExtremum, advance, (agree ..).mp failed, bind, EStateM.bind]
    | compareFault advance returned compared =>
      simp only [scanExtremum, advance, (agree ..).mp returned, bind, EStateM.bind,
        (chooses_iff ..).mp compared]
    | step advance returned compared _ ih =>
      simp only [scanExtremum, advance, (agree ..).mp returned, bind, EStateM.bind,
        (chooses_iff ..).mp compared, ih]
  · intro ran
    subst out
    induction fuel generalizing cursor best s with
    | zero =>
      simp only [scanExtremum]
      cases h : cursor.exhausted
      · exact .spent (fun next => Bool.noConfusion (h.symm.trans ((cursor_exhausted_iff _).mpr next)))
      · exact .exactEnd ((cursor_exhausted_iff _).mp h)
    | succ fuel ih =>
      simp only [scanExtremum]
      cases advance : cursor.advance with
      | none => exact .exhausted advance
      | some yielded =>
        obtain ⟨item, rest⟩ := yielded
        simp only [bind, EStateM.bind]
        cases returned : key item s with
        | error => exact .keyFault advance ((agree ..).mpr returned)
        | ok value reached =>
          dsimp only
          cases compared : chooseExtremum kind reached.heap (item, value) best with
          | error => exact .compareFault advance ((agree ..).mpr returned) ((chooses_iff ..).mpr compared)
          | ok chosen =>
            exact .step advance ((agree ..).mpr returned) ((chooses_iff ..).mpr compared) (ih rest (some chosen) reached)

theorem extremizes_iff (agree : ∀ v s o, calls v s o ↔ key v s = o)
    (input : ExtremumInput) (s : State) (out : Outcome Value) :
    Extremizes kind calls input s out ↔ extremumAt kind key input s = out := by
  constructor
  · intro ran
    cases ran with
    | acquireFault bad => simp only [extremumAt, bind, EStateM.bind, bad]
    | scan acquired scanned =>
      simp only [extremumAt, bind, EStateM.bind, acquired, (scansExtremum_iff agree ..).mp scanned]
  · intro eq
    subst out
    simp only [extremumAt, bind, EStateM.bind]
    cases acquired : acquireExtremum kind input s with
    | error => exact .acquireFault acquired
    | ok pair reached =>
      obtain ⟨guard, cursor⟩ := pair
      exact .scan acquired ((scansExtremum_iff agree ..).mpr rfl)

theorem extremizes_mono {runs : Value → State → Outcome Value → Prop}
    (lift : ∀ v s o, calls v s o → runs v s o) {input : ExtremumInput} {s : State} {out : Outcome Value}
    (ran : Extremizes kind calls input s out) : Extremizes kind runs input s out := by
  have scan {fuel : Nat} {cursor : Cursor} {best : Option Candidate} {start : State} {out : Outcome Value}
      (h : ScansExtremum kind calls fuel cursor best start out) : ScansExtremum kind runs fuel cursor best start out := by
    induction h with
    | spent h => exact .spent h
    | exactEnd h => exact .exactEnd h
    | exhausted h => exact .exhausted h
    | keyFault a h => exact .keyFault a (lift _ _ _ h)
    | compareFault a h c => exact .compareFault a (lift _ _ _ h) c
    | step a h c _ ih => exact .step a (lift _ _ _ h) c ih
  cases ran with
  | acquireFault h => exact .acquireFault h
  | scan a h => exact .scan a (scan h)

theorem extremumCalls_iff (kind : ExtremumKind) (actual : Actual) (s : State) (out : Outcome Value) :
    ExtremumCalls kind actual s out ↔ extremumCall kind actual s = out := by
  have idKey (v : Value) (s : State) (o : Outcome Value) : IdentityKey v s o ↔ (pure v : Meaning Value) s = o := eq_comm
  constructor
  · intro ran
    cases ran with
    | invalid err | noInterpreter err => simp only [extremumCall, err]; rfl
    | identity input ran => simp only [extremumCall, input, (extremizes_iff idKey ..).mp ran]
  · intro ran
    subst out
    unfold extremumCall
    cases h : unpackExtremum kind actual with
    | error => exact .invalid h
    | ok parsed =>
      obtain ⟨input, selected⟩ := parsed
      cases selected with
      | none => exact .identity h ((extremizes_iff idKey ..).mpr rfl)
      | some => exact .noInterpreter h

private theorem acquire_preserves (kind : ExtremumKind) (input : ExtremumInput) (s : State) :
    finishState (acquireExtremum kind input s) = s := by
  have other (value : Value) : finishState (acquireExtremumOther kind value s) = s := by
    have same := acquireIterator_finishState value s
    unfold acquireExtremumOther
    cases h : acquireIterator value s with
    | ok => simpa only [h, finishState] using same
    | error error final => cases error <;> simpa only [h, finishState] using same
  cases input with
  | positionals => rfl
  | iterable source =>
    cases source with
    | dict address =>
      rw [acquireExtremum, map_finishState]
      exact projectCell_finishState address (fun | .dict rows => some rows | _ => none) s
    | _ => rw [acquireExtremum] <;> first | apply other | intro _ h; cases h

theorem extremum_iterators (kind : ExtremumKind) (key : Value → Meaning Value) (input : ExtremumInput) (s : State) :
    (finishState (extremumAt kind key input s)).iterators = s.iterators := by
  have same := acquire_preserves kind input s
  simp only [extremumAt, bind, EStateM.bind]
  cases h : acquireExtremum kind input s with
  | error => simpa only [h, finishState] using congrArg State.iterators same
  | ok pair reached =>
    obtain ⟨guard, cursor⟩ := pair
    rw [h] at same
    change reached = s at same
    subst reached
    dsimp only
    cases scanExtremum kind key extremumBudget cursor none (enterIterator s guard) <;> rfl

theorem scan_exit_state {fuel : Nat} {cursor : Cursor} {best : Option Candidate} {s : State} {out : Outcome Value}
    (run : ScansExtremum kind calls fuel cursor best s out) :
    finishState out = s ∨ ∃ v before last, calls v before last ∧ finishState out = finishState last := by
  induction run with
  | spent => exact .inl rfl
  | exactEnd | exhausted =>
    rename_i best _ _
    cases best <;> exact .inl rfl
  | keyFault _ called => exact .inr ⟨_, _, _, called, rfl⟩
  | compareFault _ called _ => exact .inr ⟨_, _, _, called, rfl⟩
  | step _ called _ _ ih =>
    rcases ih with same | last
    · exact .inr ⟨_, _, _, called, same⟩
    · exact .inr last

private theorem identityScan_state {fuel : Nat} {cursor : Cursor} {best : Option Candidate}
    {s : State} {out : Outcome Value} (run : ScansExtremum kind IdentityKey fuel cursor best s out) :
    finishState out = s := by
  induction run with
  | spent => rfl
  | exactEnd | exhausted => rename_i best _ _; cases best <;> rfl
  | keyFault _ returned => cases returned
  | compareFault _ returned _ => cases returned; rfl
  | step _ returned _ _ ih => cases returned; exact ih

theorem identityExtremum_state (kind : ExtremumKind) (input : ExtremumInput) (s : State) :
    finishState (extremumAt kind pure input s) = s := by
  have idKey (v : Value) (s : State) (o : Outcome Value) : IdentityKey v s o ↔ (pure v : Meaning Value) s = o := eq_comm
  generalize eq : extremumAt kind pure input s = result
  have ran := (extremizes_iff idKey input s result).mpr eq
  have same := acquire_preserves kind input s
  cases ran with
  | acquireFault h => simpa only [h, finishState] using same
  | @scan guard cursor reached out h scanned =>
    simp only [h, finishState] at same
    subst reached
    have kept := identityScan_state scanned
    cases guard <;> cases out <;> cases kept <;> rfl

private theorem finish_reference {kind : ExtremumKind} {best : Option Candidate} {s final : State} {item : Value}
    (ok : finishExtremum kind best s = .ok item final) : ∃ chosen, best = some chosen ∧ item = chosen.1 := by
  cases best with
  | none => cases ok
  | some selected =>
    obtain ⟨value, key⟩ := selected
    cases ok
    exact ⟨_, rfl, rfl⟩

theorem scan_reference {fuel : Nat} {cursor : Cursor} {best : Option Candidate} {s final : State} {item : Value}
    (run : ScansExtremum kind calls fuel cursor best s (.ok item final)) :
    item ∈ cursor.collect ∨ ∃ chosen, best = some chosen ∧ item = chosen.1 := by
  generalize eq : (EStateM.Result.ok item final : Outcome Value) = result at run
  induction run generalizing item final with
  | spent | keyFault | compareFault => cases eq
  | exactEnd | exhausted => exact .inr (finish_reference eq.symm)
  | @step fuel cursor rest best value key state reached chosen result advanced _ picked _ ih =>
    have collected : cursor.collect = value :: rest.collect :=
      (cursorCollects_iff_collect ..).mp (.next advanced ((cursorCollects_iff_collect ..).mpr rfl))
    rcases ih eq with fromRest | ⟨selected, same, selectedItem⟩
    · exact .inl (collected ▸ List.mem_cons_of_mem _ fromRest)
    · cases same
      cases picked with
      | first | better => exact .inl (collected ▸ selectedItem ▸ List.mem_cons_self)
      | keep => exact .inr ⟨_, rfl, selectedItem⟩

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins
