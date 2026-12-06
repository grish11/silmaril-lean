module

public import Silmaril.Languages.Starlark.Functions.Builtins.Sorted.Key.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.SortedKey

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists Lists.Iteration

theorem sortsKeyAt_iff {callback : Lists.Value → Meaning Lists.Value}
    {calls : Lists.Value → State → Outcome Lists.Value → Prop}
    (agree : ∀ v s o, calls v s o ↔ callback v s = o) (source : Lists.Value) (reverse : Bool)
    (s : State) (out : Outcome Lists.Value) :
    SortsKeyAt calls source reverse s out ↔ sortedKeyAt callback source reverse s = out :=
  Proofs.Languages.Starlark.Functions.Builtins.sortsKeyAt_iff agree source reverse s out

theorem sortsKeyAt_mono {calls runs : Lists.Value → State → Outcome Lists.Value → Prop}
    (lift : ∀ v s o, calls v s o → runs v s o) {source : Lists.Value} {reverse : Bool} {s : State} {out : Outcome Lists.Value}
    (ran : SortsKeyAt calls source reverse s out) : SortsKeyAt runs source reverse s out :=
  Proofs.Languages.Starlark.Functions.Builtins.sortsKeyAt_mono lift ran

theorem sortedKey_iterators (callback : Lists.Value → Meaning Lists.Value) (source : Lists.Value)
    (reverse : Bool) (s : State) :
    (finishState (sortedKeyAt callback source reverse s)).iterators = s.iterators :=
  Proofs.Languages.Starlark.Functions.Builtins.sortedKey_iterators callback source reverse s

/-- After the callbacks, the only heap change is a fresh result list. Its
fields permute the exact input references; apply `StableSort.runs_ties` to
its decorated run (with the tie predicate on `Prod.snd`). -/
theorem sortsKeyItems_layout {calls : Lists.Value → State → Outcome Lists.Value → Prop} {reverse : Bool}
    {items : List Lists.Value} {s final : State} {value : Lists.Value}
    (run : SortsKeyItems calls reverse items s (.ok value final)) :
    ∃ pairs reached sorted,
      Decorates calls items s (.ok pairs reached) ∧ pairs.map Prod.fst = items ∧
      StableSort.Runs (KeyBefore reached.heap reverse) pairs [] none (sorted, none) ∧
      (sorted.map Prod.fst).Perm items ∧ value = .list reached.heap.size ∧
      final.heap = reached.heap.push ⟨.list (sorted.map Prod.fst), false⟩ :=
  Proofs.Languages.Starlark.Functions.Builtins.sortsKeyItems_layout run

/-- A callback fault has no comparison premise. A comparison fault runs
only after all callbacks; either way the reached state has no result list. -/
theorem sortsKeyItems_error {calls : Lists.Value → State → Outcome Lists.Value → Prop} {reverse : Bool}
    {items : List Lists.Value} {s reached : State} {error : Error}
    (run : SortsKeyItems calls reverse items s (.error error reached)) :
    Decorates calls items s (.error error reached) ∨
      ∃ pairs sorted, Decorates calls items s (.ok pairs reached) ∧
        StableSort.Runs (KeyBefore reached.heap reverse) pairs [] none (sorted, some error) :=
  Proofs.Languages.Starlark.Functions.Builtins.sortsKeyItems_error run

end Silmaril.Languages.Starlark.Functions.Builtins
