module

public import Silmaril.Logic.ACL2.Translated.Guards.Defs

@[expose] public section

/-!
Guard verification for a recursive translated definition.

The guard layer (`Guards`) runs a checked term, calling every declared function through an
`Interpretation` after checking that function's guard. A recursive definition calls its own
symbol. `SelfCall` states the two model assumptions under which `Guards.Verified` is ACL2's guard
theorem for such a definition:

* the self symbol's guard is the definition's own guard, so the obligation of each recursive call
  on an executed branch is the guard at that call's arguments (ACL2's recursive-call guard
  obligation);
* the self symbol is interpreted by the admitted total function, for example the natural-rank
  interpretation of `ACL2.Recursive.Block`.

Under these assumptions guarded execution of the body, from arguments satisfying the guard, returns
the admitted total value (`RecursiveGuards.guarded_agrees`). Each recursive call it makes passes
the definition's own guard, and `Verified` holds for every argument, so the same holds at every
nested call; the admitted decrease bounds the depth.
-/

namespace Silmaril.Logic.ACL2.Translated.RecursiveGuards

open Standard Guards

variable {S : Signature}

/-- Model assumptions for the definition's own symbol: guarded by its guard, and interpreted by
the admitted total function. -/
structure SelfCall (M : Interpretation S) (G : GuardTable S) {formals : List Name} {guardRaw : Raw}
    (guard : Checked S formals guardRaw) (fn : S.Symbol formals.length)
    (total : (Fin formals.length → Object) → Object) : Prop where
  guarded : ∀ args, G.external fn args = decide (guard.eval M args ≠ Object.nil)
  admitted : ∀ args, M fn args = total args

end Silmaril.Logic.ACL2.Translated.RecursiveGuards
