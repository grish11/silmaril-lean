module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Control.Thms
import Silmaril.Proofs.Calculi.MLIRSSA.Ordered.Loops.Deterministic

/-! # Reuse existing fallible blocks and certify a finite number of loop activations -/

public section

namespace Silmaril.MLIRSSA.Ordered.Loops

open Silmaril.SSA.RVSDG (Dialect)
open Silmaril.SSA.RVSDG.MLIR.Graph.Feedback (Code Operands)

variable {V : Type} {D : Dialect.{0,0} V PUnit} (M : Ordered.Model D)
  {g : Scope V} {a b : Row V}

theorem acyclic_eq (c : Ordered.Block D g b) (env : Ordered.Env M g) (s : M.State) :
    run (deterministic M) c.val env s = {encode (Ordered.run M c env s)} :=
  Proofs.acyclic_eq M c.val c.property env s

/-- Compare the effectful and pure compilers on the entire earlier fragment. -/
theorem acyclic_lower (c : Ordered.Block D g b) (env : Ordered.Env M g) (s : M.State) :
    (interpretation (deterministic M)).interp (lower c.val) (.unit, (env, s)) =
      {Ordered.eval M (Ordered.lower c) env s} := by
  erw [lower_correct, acyclic_eq, Ordered.eval_lower]
  rfl

variable (body : Ordered.Block D [a] (.control 2 :: a))

theorem activation_tick :
    activation (deterministic M) (run (deterministic M) body.val) = fun p => {tick M body p} := by
  funext p
  erw [activation, acyclic_eq, Set.image_singleton]
  rfl

/-- A successful budget certificate, including a fault, determines what
happens before any continuation. The continuation itself may be cyclic. -/
theorem feedback_of_drive (w : Operands g a) (k : Code D (g ++ [a]) b)
    (env : Ordered.Env M g) (s : M.State) {n : Nat} {y : Result (deterministic M) a}
    (h : drive (tick M body) n (w.read .nil env, s) = .inl y) :
    run (deterministic M) (.feedback w body.val k) env s =
      y.elim (fun e => {Sum.inl e}) (fun r => run (deterministic M) k (env.snoc r.1) r.2) := by
  erw [run, activation_tick, drive_exact _ h, sequence_singleton]
  rfl

end Silmaril.MLIRSSA.Ordered.Loops
