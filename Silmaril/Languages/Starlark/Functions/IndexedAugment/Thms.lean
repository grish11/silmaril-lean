module

public import Silmaril.Languages.Starlark.Functions.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Functions.IndexedAugment

public section

namespace Silmaril.Languages.Starlark.Functions

open Lists
open Lists.Iteration (Flow)

/-- The independent continuation rules agree on the complete outcome, including
allocation before the attempted write and the state on either kind of fault. -/
theorem finishesIndexAugment_iff (target index : Lists.Value) (op : AugmentedOp) (previous : Lists.Value)
    (rhs : Outcome Lists.Value) (out : Outcome Flow) :
    FinishesIndexAugment target index op previous rhs out ↔ finishIndexAugment target index op previous rhs = out :=
  Proofs.Languages.Starlark.Functions.finishesIndexAugment_iff target index op previous rhs out

/-- A plan refusal has no allocation or store. A successful plan appends one
set and passes precisely that state to the ordinary list store, which can fail. -/
theorem finishIndexUnion_after_plan (receiver left right : Address) (index : Lists.Value) (reached : State) :
    finishIndexAugment (.list receiver) index .bitOr (.set left) (.ok (.set right) reached) =
      match GoSet.planUnion reached.heap left (some (.set right)) with
      | .error error => .error error reached
      | .ok members =>
        let allocated : State := { reached with heap := reached.heap.push ⟨.set members, false⟩ }
        Outcome.resume (writeIndex (.list receiver) index (.set reached.heap.size) allocated) fun _ => pure .next :=
  Proofs.Languages.Starlark.Functions.finishIndexUnion_after_plan receiver left right index reached

end Silmaril.Languages.Starlark.Functions
