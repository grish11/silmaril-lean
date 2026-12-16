module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Syntax
import Silmaril.Proofs.Calculi.MLIRSSA.Ordered.Loops.Execution

/-! # Exact finite outcomes, including nested feedback and faults -/

public section

namespace Silmaril.MLIRSSA.Ordered.Loops

open Silmaril.SSA.RVSDG (Dialect)
open Silmaril.SSA.RVSDG.MLIR.Graph.Feedback (Code)

variable {V : Type} {D : Dialect.{0,0} V PUnit} (M : Model D)
  {g : Scope V} {a b : Row V} {Γ : SSA.Ctx (sig D)}

/-- No determinism, progress or termination assumption. The ambient
context is arbitrary, so each isolated body uses only its fresh input. -/
theorem compile_correct (c : Code D g b) (d : (interpretation M).ctx Γ) (env : Env M g) (s : M.State) :
    (interpretation M).interp (compile c (Γ := Γ)) (d, (env, s)) = run M c env s :=
  Proofs.compile_correct M c d env s

theorem lower_correct (c : Code D g b) (env : Env M g) (s : M.State) :
    (interpretation M).interp (lower c) (.unit, (env, s)) = run M c env s :=
  compile_correct M c (Γ := []) .unit env s

/-- All exits and all backedges of *one* activation agree, including
the updated carry and state. This is stronger than whole-loop exit equality. -/
theorem activation_eq (body : Code D [a] (.control 2 :: a)) (d : (interpretation M).ctx Γ) :
    (fun p => (interpretation M).interp (loopBody (Γ := Γ) (compile body)) (d, p)) =
      activation M (run M body) := by
  funext p
  erw [Proofs.loopBody_eq, compile_correct]
  rfl

/-- Validate an independently generated, possibly cyclic, typed program. -/
theorem candidate_iff (c : Code D g b) (t : Program D g b) :
    (interpretation M).interp t = (interpretation M).interp (lower c) ↔
      ∀ (env : Env M g) (s : M.State), (interpretation M).interp t (.unit, (env, s)) = run M c env s :=
  ⟨fun h env s => (congrFun h _).trans (lower_correct M c env s),
    fun h => funext fun ⟨_, env, s⟩ => (h env s).trans (lower_correct M c env s).symm⟩

theorem satisfaction (c d : Code D g b) :
    (interpretation M).interp (lower c) = (interpretation M).interp (lower d) ↔ run M c = run M d := by
  rw [candidate_iff]
  exact ⟨fun h => funext fun e => funext fun s => (lower_correct M c e s).symm.trans (h e s),
    fun h e s => (lower_correct M c e s).trans (congrFun (congrFun h e) s)⟩

end Silmaril.MLIRSSA.Ordered.Loops
