module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Control.Thms
import Silmaril.Proofs.Calculi.MLIRSSA.Ordered.Loops.Validation

/-! # Local validation on an inductive invariant -/

public section

namespace Silmaril.MLIRSSA.Ordered.Loops

open SSA.TypeModel (Reach)
open Silmaril.SSA.RVSDG (Dialect)
open Silmaril.SSA.RVSDG.MLIR.Graph.Feedback (Code Operands)

variable {X Y : Type} {f t : X → Set (Y ⊕ X)} {x : X}

/-- Comparing one activation on a closed invariant preserves and reflects
both finite exits and infinite sequences of completed backedges. -/
theorem agree_on (P : X → Prop) (closed : ∀ x z, P x → backedge f x z → P z)
    (same : ∀ x, P x → f x = t x) (hx : P x) :
    {y | Reach f x y} = {y | Reach t x y} ∧
      (InfiniteTrace (backedge f) x ↔ InfiniteTrace (backedge t) x) :=
  Proofs.agree_on P closed same hx

variable {V : Type} {D : Dialect.{0,0} V PUnit} (M : Model D) {g : Scope V} {a b : Row V}

/-- Replace the compiled body by a typed candidate. It may differ
outside the invariant, or inspect enclosing names. Compare transitions
with the actual outer input fixed. The continuation may also contain loops. -/
theorem replace_body (w : Operands g a) (body : Code D [a] (.control 2 :: a))
    (k : Code D (g ++ [a]) b) (t : Program D [a] (.control 2 :: a) [packet a, frame g])
    (env : Env M g) (s : M.State) (P : Carry M a → Prop)
    (init : P (w.read .nil env, s))
    (closed : ∀ x z, P x → backedge (activation M (run M body)) x z → P z)
    (same : ∀ x, P x → activation M (run M body) x =
      (interpretation M).interp (loopBody t) ((.unit, (env, s)), x)) :
    (interpretation M).interp (continueWith (iterate w t) (compile k)) (.unit, (env, s)) =
      run M (.feedback w body k) env s :=
  Proofs.replace_body M w body k t env s P init closed same

end Silmaril.MLIRSSA.Ordered.Loops
