module

public import Silmaril.Languages.Python.Core.Closure.Iterator.Collect.Defs

public section

namespace Silmaril.Languages.Python.Core.Closure.Executor.IdentityList

theorem fill_cutoff {H : Type} (ops : Preparation H) (globals : GlobalLookup) (table : CodeTable)
    (iterator : Value) (result : FlatList) (heap : H) :
    fill ops globals table iterator result 0 heap = .error .unsupportedPreparedCall heap := rfl

/-- A yielded item reaches the append in the post-resume heap; only a
successful append permits the next advance. -/
theorem fill_append {H : Type} (ops : Preparation H) (globals : GlobalLookup) (table : CodeTable)
    (iterator item : Value) (result : FlatList) (fuel : Nat) (heap resumed appended : H)
    (pulled : advanceIteratorWith ops globals heap iterator table = .ok item resumed)
    (stored : commitFlatListCall ops resumed .append result item = .ok .none appended) :
    fill ops globals table iterator result (fuel + 1) heap = fill ops globals table iterator result fuel appended := by
  simp [fill, pulled, stored]

theorem fill_exhausted {H : Type} (ops : Preparation H) (globals : GlobalLookup) (table : CodeTable)
    (iterator : Value) (result : FlatList) (fuel : Nat) (heap reached : H)
    (pulled : advanceIteratorWith ops globals heap iterator table = .error stopGenerator reached) :
    fill ops globals table iterator result (fuel + 1) heap = .ok (.flatList result) reached := by
  rw [fill, pulled]
  rfl

end Silmaril.Languages.Python.Core.Closure.Executor.IdentityList
