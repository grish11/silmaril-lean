module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Thms
public import Silmaril.Calculi.MLIRSSA.Ordered.Exits.Defs

/-! # Two-exit SSA for arbitrary ordered feedback -/

@[expose] public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Exits

open Silmaril.SSA.RVSDG (Dialect)
open Silmaril.SSA.RVSDG.MLIR.Graph.Feedback (Code)
open Ordered.Exits (exits)

variable {V : Type} {D : Dialect.{0,0} V PUnit} {g : Scope V} {b : Row V}

/-- Discriminate the outcome *after* the iteration. The successful
branch is label zero. Label one receives the fault and current state. -/
def tree (c : Code D g b) : SSA.Rgn (sig D) [frame g] (exits b) :=
  .case (lower c) (.br (.s .z) (.var .z)) (.br .z (.var .z))

noncomputable def graph (c : Code D g b) : SSA.Ord.WfProg (sig D) [frame g] (exits b) :=
  (tree c).strict.erase

/-- The record encoding has a leading empty summand. -/
def record {E X : Type} : E ⊕ X → (PEmpty ⊕ E) ⊕ X := Sum.map Sum.inr id

end Silmaril.MLIRSSA.Ordered.Loops.Exits
