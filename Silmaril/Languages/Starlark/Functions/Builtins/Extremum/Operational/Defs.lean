module

public import Silmaril.Languages.Starlark.Functions.Builtins.Extremum.Defs
public import Silmaril.Languages.Starlark.Lists.Comparison.Operational.Defs

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists
open Lists.Iteration (Cursor enterIterator restoreIterators)

/-- A tied or worse key retains the incumbent pair, not merely its key value. -/
inductive ChoosesExtremum (kind : ExtremumKind) (heap : Heap) (new : Candidate) :
    Option Candidate → Except Error Candidate → Prop where
  | first : ChoosesExtremum kind heap new none (.ok new)
  | better {best : Candidate} : Comparison.OrderedAt heap kind.order Comparison.defaultDepth new.2 best.2 (.ok true) →
      ChoosesExtremum kind heap new (some best) (.ok new)
  | keep {best : Candidate} : Comparison.OrderedAt heap kind.order Comparison.defaultDepth new.2 best.2 (.ok false) →
      ChoosesExtremum kind heap new (some best) (.ok best)
  | fault {best : Candidate} {error : Error} :
      Comparison.OrderedAt heap kind.order Comparison.defaultDepth new.2 best.2 (.error error) →
      ChoosesExtremum kind heap new (some best) (.error error)

/-- Reached calls are sequenced by the cursor. A key error skips comparison;
comparison faults skip the tail. Cutoff does not advance the next item. -/
inductive ScansExtremum (kind : ExtremumKind) (calls : Lists.Value → State → Outcome Lists.Value → Prop) :
    Nat → Cursor → Option Candidate → State → Outcome Lists.Value → Prop where
  | spent {cursor : Cursor} {best : Option Candidate} {state : State} : cursor.advance ≠ none →
      ScansExtremum kind calls 0 cursor best state (.error (.extremumWorkLimit kind extremumBudget) state)
  | exactEnd {cursor : Cursor} {best : Option Candidate} {state : State} : cursor.advance = none →
      ScansExtremum kind calls 0 cursor best state (finishExtremum kind best state)
  | exhausted {fuel : Nat} {cursor : Cursor} {best : Option Candidate} {state : State} : cursor.advance = none →
      ScansExtremum kind calls (fuel + 1) cursor best state (finishExtremum kind best state)
  | keyFault {fuel : Nat} {cursor rest : Cursor} {best : Option Candidate} {item : Lists.Value}
      {state reached : State} {error : Error} :
      cursor.advance = some (item, rest) → calls item state (.error error reached) →
      ScansExtremum kind calls (fuel + 1) cursor best state (.error error reached)
  | compareFault {fuel : Nat} {cursor rest : Cursor} {best : Option Candidate} {item key : Lists.Value}
      {state reached : State} {error : Error} :
      cursor.advance = some (item, rest) → calls item state (.ok key reached) →
      ChoosesExtremum kind reached.heap (item, key) best (.error error) →
      ScansExtremum kind calls (fuel + 1) cursor best state (.error error reached)
  | step {fuel : Nat} {cursor rest : Cursor} {best : Option Candidate} {item key : Lists.Value}
      {state reached : State} {chosen : Candidate} {out : Outcome Lists.Value} :
      cursor.advance = some (item, rest) → calls item state (.ok key reached) →
      ChoosesExtremum kind reached.heap (item, key) best (.ok chosen) → ScansExtremum kind calls fuel rest (some chosen) reached out →
      ScansExtremum kind calls (fuel + 1) cursor best state out

inductive Extremizes (kind : ExtremumKind) (calls : Lists.Value → State → Outcome Lists.Value → Prop)
    (input : ExtremumInput) (state : State) : Outcome Lists.Value → Prop where
  | acquireFault {error : Error} {reached : State} : acquireExtremum kind input state = .error error reached →
      Extremizes kind calls input state (.error error reached)
  | scan {guard : Option Address} {cursor : Cursor} {reached : State} {out : Outcome Lists.Value} :
      acquireExtremum kind input state = .ok (guard, cursor) reached →
      ScansExtremum kind calls extremumBudget cursor none (enterIterator reached guard) out →
      Extremizes kind calls input state (restoreIterators reached.iterators out)

abbrev IdentityKey (item : Lists.Value) (state : State) (out : Outcome Lists.Value) : Prop :=
  out = .ok item state

inductive ExtremumCalls (kind : ExtremumKind) (actual : Actual) (state : State) : Outcome Lists.Value → Prop where
  | invalid {error : Error} : unpackExtremum kind actual = .error error →
      ExtremumCalls kind actual state (.error error state)
  | noInterpreter {input : ExtremumInput} {key : Lists.Value} : unpackExtremum kind actual = .ok (input, some key) →
      ExtremumCalls kind actual state (.error (.extremumKeyUnsupported kind) state)
  | identity {input : ExtremumInput} {out : Outcome Lists.Value} : unpackExtremum kind actual = .ok (input, none) →
      Extremizes kind IdentityKey input state out → ExtremumCalls kind actual state out

end Silmaril.Languages.Starlark.Functions.Builtins
