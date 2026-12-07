module

public import Silmaril.Languages.Starlark.Functions.Builtins.Catch.Observation.Defs

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins.Catch

open Lists
open Lists.Iteration (restoreIterators)

inductive Finishes : Outcome Lists.Value → Outcome Lists.Value → Prop where
  | returned {value : Lists.Value} {state : State} :
      Finishes (.ok value state) (.ok (.scalar .none) state)
  | delivered {err : Error} {state : State} {bytes : Array UInt8} :
      errorBytes? err = some bytes → bytes.size ≤ sequenceSizeLimit →
      Finishes (.error err state) (.ok (Lists.Value.ofStringBytes bytes) state)
  | tooLarge {err : Error} {state : State} {bytes : Array UInt8} :
      errorBytes? err = some bytes → sequenceSizeLimit < bytes.size →
      Finishes (.error err state) (.error (.sequenceSizeLimit bytes.size) state)
  | propagated {err : Error} {state : State} : errorBytes? err = none →
      Finishes (.error err state) (.error err state)

inductive Runs (callback : Lists.Value → State → Outcome Lists.Value → Prop)
    (actual : Actual) (state : State) : Outcome Lists.Value → Prop where
  | rejected {err : Error} : unpack actual = .error err → Runs callback actual state (.error err state)
  | called {fn : Lists.Value} {reached out : Outcome Lists.Value} :
      unpack actual = .ok fn → callback fn state reached →
      Finishes (restoreIterators state.iterators reached) out → Runs callback actual state out

end Silmaril.Languages.Starlark.Functions.Builtins.Catch
