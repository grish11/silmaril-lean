module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Control.Thms
import Silmaril.Proofs.Calculi.MLIRSSA.Ordered.Loops.Execution

public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Proofs

open SSA.TypeModel (Reach)
open Silmaril.SSA.RVSDG (Dialect)
open Silmaril.SSA.RVSDG.MLIR.Graph.Feedback (Code Operands)

variable {X Y : Type} {f t : X → Set (Y ⊕ X)} {x : X} {y : Y} {P : X → Prop}

private theorem transfer
    (closed : ∀ x z, P x → backedge f x z → P z) (same : ∀ x, P x → f x = t x) (hx : P x) :
    (∀ y, Reach f x y → Reach t x y) ∧ (InfiniteTrace (backedge f) x → InfiniteTrace (backedge t) x) := by
  constructor
  · intro y path
    induction path with
    | done h => exact .done (same _ hx ▸ h)
    | step h _ ih => exact .step (same _ hx ▸ h) (ih (closed _ _ hx h))
  · rintro ⟨v, first, step⟩
    have inv (n : Nat) : P (v n) := by
      induction n with
      | zero => rwa [first]
      | succ n ih => exact closed _ _ ih (step n)
    exact ⟨v, first, fun n => by rw [backedge, ← same _ (inv n)]; exact step n⟩

theorem agree_on (P : X → Prop) (closed : ∀ x z, P x → backedge f x z → P z)
    (same : ∀ x, P x → f x = t x) (hx : P x) :
    {y | Reach f x y} = {y | Reach t x y} ∧
      (InfiniteTrace (backedge f) x ↔ InfiniteTrace (backedge t) x) := by
  have h := transfer closed same hx
  have h' := transfer (fun x z hp e => closed x z hp (by rw [backedge, same x hp]; exact e))
    (fun x hp => (same x hp).symm) hx
  exact ⟨Set.ext fun y => ⟨h.1 y, h'.1 y⟩, h.2, h'.2⟩

variable {V : Type} {D : Dialect.{0,0} V PUnit} (M : Model D) {g : Scope V} {a b : Row V}

theorem replace_body (w : Operands g a) (body : Code D [a] (.control 2 :: a))
    (k : Code D (g ++ [a]) b) (t : Program D [a] (.control 2 :: a) [packet a, frame g])
    (env : Env M g) (s : M.State) (P : Carry M a → Prop)
    (init : P (w.read .nil env, s))
    (closed : ∀ x z, P x → backedge (activation M (run M body)) x z → P z)
    (same : ∀ x, P x → activation M (run M body) x =
      (interpretation M).interp (loopBody t) ((.unit, (env, s)), x)) :
    (interpretation M).interp (continueWith (iterate w t) (compile k)) (.unit, (env, s)) =
      run M (.feedback w body k) env s := by
  have e := (agree_on P closed same init).1
  erw [continue_eq, iterate_eq, run]
  exact congrArg₂ sequence e.symm (funext fun q => compile_correct M k _ _ _)

end Silmaril.MLIRSSA.Ordered.Loops.Proofs
