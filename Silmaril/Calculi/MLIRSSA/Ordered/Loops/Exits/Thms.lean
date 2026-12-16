module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Exits.Defs
import Silmaril.Proofs.Calculi.MLIRSSA.Ordered.Loops.Exits.Dispatch

/-! # Validate a cyclic reference against independently produced lexical or ordinary SSA -/

public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Exits

open Silmaril.SSA.RVSDG (Dialect)
open Silmaril.SSA.RVSDG.MLIR.Graph.Feedback (Code)
open Ordered.Exits (exits)

variable {V : Type} {D : Dialect.{0,0} V PUnit} (M : Model D) {g : Scope V} {b : Row V}

theorem tree_value (c : Code D g b) (env : Env M g) (s : M.State) :
    (interpretation M).interpL (tree c).tr (.unit, (env, s)) = record '' run M c env s :=
  Proofs.tree_value M c env s

/-- Check the entire finite relation. For an ordinary candidate `p`
use its checked region `p.der.reg p.prog` as `r`. -/
theorem candidate_iff (c : Code D g b) (r : SSA.Rgn (sig D) [frame g] (exits b)) :
    (interpretation M).interpL r.tr = (interpretation M).interpL (tree c).tr ↔
      ∀ (env : Env M g) (s : M.State), (interpretation M).interpL r.tr (.unit, (env, s)) =
        record '' run M c env s :=
  ⟨fun h env s => (congrFun h _).trans (tree_value M c env s),
    fun h => funext fun ⟨_, env, s⟩ => (h env s).trans (tree_value M c env s).symm⟩

theorem tree_satisfaction (c d : Code D g b) :
    (interpretation M).interpL (tree c).tr = (interpretation M).interpL (tree d).tr ↔
      run M c = run M d :=
  Proofs.tree_satisfaction M c d

theorem graph_eq_tree (c : Code D g b) :
    (interpretation M).interpL ((graph c).der.reg (graph c).prog).tr =
      (interpretation M).interpL (tree c).tr := by
  erw [graph, SSA.Ord.SRgn.reg_erase]
  exact (interpretation M).sound_lab (tree c).strict_eqv

theorem graph_satisfaction (c d : Code D g b) :
    (interpretation M).interpL ((graph c).der.reg (graph c).prog).tr =
      (interpretation M).interpL ((graph d).der.reg (graph d).prog).tr ↔ run M c = run M d := by
  rw [graph_eq_tree, graph_eq_tree]
  exact tree_satisfaction M c d

end Silmaril.MLIRSSA.Ordered.Loops.Exits
