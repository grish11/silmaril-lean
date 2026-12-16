module

public import Silmaril.SSA.AssertionFlowcharts.Partial.Thms
public import Silmaril.SSA.AssertionFlowcharts.ActiveLoop.Thms

/-! Distinguish dead code from an action actually called by a loop. -/

namespace Silmaril.SSA.AssertionFlowcharts.Partial

open _root_.SSA Ref
open AssertionCompleteness (Interpretation realize unitActions spin spin_den)
open ActiveLoop (sig Exit tested active silent model specs effects)

/-- The initial back edge diverges. Its continuation contains the
test and the state-changing loop, but cannot be reached. -/
private def exampleGraph : Reg sig [] Exit := .slet (.lam (tested active)) silent

example : ¬ Pure exampleGraph := fun h => h.1.2.2.2.1

example : Pure (cut exampleGraph) := cut_pure _

private theorem leaf (i : Interpretation sig) (γ : i.model.env []) :
    Leaf ((realize i.model exampleGraph).den γ) := by
  left
  change Tree.bind ((spin (I := i.model)).den γ) _ = ⊥
  rw [spin_den, Tree.bot_bind]

private theorem actions : unitActions exampleGraph :=
  ⟨⟨trivial, trivial, trivial, ⟨rfl, rfl⟩, trivial⟩, trivial, trivial, trivial⟩

private theorem valid (i : Interpretation sig) :
    (language sig).Valid i () exampleGraph exampleGraph () :=
  (valid_iff actions actions).mpr (fun j γ => ⟨leaf j γ, rfl⟩) i

example : PureLoop.Control (specs model) effects (.arr .unit .top .none)
    (realize model exampleGraph) (realize model (cut exampleGraph)) .top :=
  cut_control _ _ (valid ActiveLoop.changing.toInterpretation).1.typ
    (fun γ _ => leaf ActiveLoop.changing.toInterpretation γ)

example : (faulting model).mach.step ⟨.tick, .unit⟩ ⟨false⟩ = none :=
  fault_step model .tick .unit rfl _

example : ¬ ∀ i, (language sig).Valid i (Γ := []) (l := Exit) () (tested active) (tested silent) () := by
  intro h
  obtain e | h := ActiveLoop.tested_iff.mp (h ⟨ℕ, ActiveLoop.Cell, faulting model⟩)
  · exact Sum.inr_ne_inl e
  obtain ⟨O, he, _⟩ := h ⟨false⟩
  exact Option.some_ne_none O (he.symm.trans (fault_step model .tick .unit rfl _))

end Silmaril.SSA.AssertionFlowcharts.Partial
