module

public import Silmaril.Calculi.MLIRSSA.Ordered.State

public section

namespace Silmaril.MLIRSSA.Ordered.Proofs

open Silmaril.SSA.RVSDG (Dialect Locals Tuple)
open Silmaril.SSA.RVSDG.OrderedRuntime.Structured (Values)
open Silmaril.SSA.RVSDG.MLIR.Graph.Feedback (Code StraightBlock)

variable {V : Type} {D : Dialect.{0,0} V PUnit} {g : Scope V} {b : Row V}
  (value : V → Type) (σ : Type)
  (step : ∀ {a b}, D a b → Tuple (Values value) a → StateM σ (Tuple (Values value) b))

theorem state_eq (c : Code D g b) (h : c.StraightLine) (env : Locals (Values value) g) (s : σ) :
    encode (c.runStraightLine (ofState value σ step).step h env s) =
      .inr (c.runStraightLine step h env s) := by
  induction c generalizing s with
  | «yield» => simp only [Code.runStraightLine]; rfl
  | prim f w k ih =>
    simp only [Code.runStraightLine]
    exact ih h (env.snoc (step f (w.read .nil env) s).1) (step f (w.read .nil env) s).2
  | choose | feedback => exact h.elim

theorem state_satisfaction (c d : StraightBlock D g b) :
    run (ofState value σ step) (ofStraight c) = run (ofState value σ step) (ofStraight d) ↔
      c.val.runStraightLine step c.property = d.val.runStraightLine step d.property := by
  have atInput (c : StraightBlock D g b) (env : Locals (Values value) g) (s : σ) :
      encode (run (ofState value σ step) (ofStraight c) env s) =
        .inr (c.val.runStraightLine step c.property env s) := by
    erw [run_straight]
    exact state_eq value σ step c.val c.property env s
  constructor
  · intro h
    funext env s
    exact Sum.inr.inj ((atInput c env s).symm.trans (h ▸ atInput d env s))
  · intro h
    funext env s
    apply encode_injective
    erw [atInput, atInput, h]

end Silmaril.MLIRSSA.Ordered.Proofs
