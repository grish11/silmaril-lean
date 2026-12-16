module

public import Silmaril.SSA.AssertionFlowcharts.UnitAction.Defs
import Silmaril.Proofs.SSA.AssertionFlowcharts.UnitModel

/-! Consequences of the pinned framed step specification. -/

@[expose] public section

namespace Silmaril.SSA.AssertionFlowcharts.UnitAction

open _root_.SSA Ref Nom

/-- Take the owned state to be empty and the entire state as the frame.
The specification determines the outcome up to unused private names. -/
theorem World.tick_step (i : World) (w : i.State) :
    i.model.mach.step ⟨.tick, .unit⟩ w = some {Res.mk ∅ (PUnit.unit, w)} :=
  Proofs.step i w

theorem World.readOnly (i : World) : i.model.ReadOnly .tick := Proofs.readOnly i

theorem World.deterministic (i : World) : i.model.Deterministic .tick := Proofs.deterministic i

abbrev World.eff (i : World) : EffAlg i.model :=
  effects i.model i.readOnly i.deterministic

/-- An inhabited class, with the standard infinite name and value spaces. -/
noncomputable def heaps : World where
  toInterpretation := ⟨ℕ, Heap ℕ, heapModel⟩
  equivariant := by exact Proofs.equivariant
  noInvent := by exact Proofs.noInvent
  w1 := Heap.w1
  w2 := Std.w2
  valid := by exact Proofs.valid

end Silmaril.SSA.AssertionFlowcharts.UnitAction
