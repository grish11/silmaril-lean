module

public import Silmaril.Logic.ACL2.Recursive.Defs
public import Mathlib.Logic.Relation

@[expose] public section

/-!
Activations of a recursive block.

`Body.evalWith`, and with it the admitted interpretation (`interpretBy`), evaluates exactly the
recursive calls on the taken branches of a body. `Body.CallsSatisfy` quantifies over the same calls.
`Activates state next` says that `next` is one of them: every call predicate the body of `state`
satisfies at `state` holds of `next`. `Reaches` is its reflexive-transitive closure, the
activations of a recursion started at a given call. No second evaluator is involved.
-/

namespace Silmaril.Logic.ACL2.Recursive

variable {S : Signature} (B : Block S) (M : Model S)

/-- `next` is a recursive call on the taken branches of `state`'s body. -/
def Block.Activates (state next : Call B.members M.primitives.Value) : Prop :=
  ∀ p, (B.body state.symbol).CallsSatisfy M state.args p → p next

/-- The activations reachable from a call, including the call itself. -/
def Block.Reaches : Call B.members M.primitives.Value → Call B.members M.primitives.Value → Prop :=
  Relation.ReflTransGen (B.Activates M)

end Silmaril.Logic.ACL2.Recursive
