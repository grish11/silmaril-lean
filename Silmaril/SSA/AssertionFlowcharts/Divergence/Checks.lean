module

public import Silmaril.SSA.AssertionFlowcharts.Divergence.Branch

/-! Checked examples for divergence with state-changing instructions. -/

namespace Silmaril.SSA.AssertionFlowcharts.Divergence

open _root_.SSA Ref SepAlg
open AssertionCompleteness (realize ControlEq)
open ActiveLoop (sig model specs effects Exit active silent branch tested
  equivariant noInvent w1 w2 spec_valid)

example : Certificate (specs model) effects (.arr .unit .top .none)
    (realize model (tested (Γ := []) active)) (realize model (tested silent)) .top :=
  tested_certificate .top

private abbrev tag : Tm sig .pure [.sum .unit .unit] (.sum .unit .unit) := .var .z

example : model.val tag (.unit, .inl .unit) = .inl .unit ∧
    model.val tag (.unit, .inr .unit) = .inr .unit := by
  simp only [tag, Model.val, Model.var, and_self]

example : EqReg (.arr .unit .top .none)
    (realize model (branch tag active)) (realize model (branch tag silent)) .top :=
  Certificate.sound equivariant noInvent w1 w2 spec_valid (fun _ _ _ _ h => h.elim)
    (branch_certificate tag .top .none)

example (e : EffAlg model) : ¬ ∃ d : Der (specs model) e (.eqReg (.arr .unit .top .none)
    (realize model (branch tag active)) (realize model (branch tag silent)) .top), ControlEq d := by
  intro d
  have h := (ActiveLoop.branch_control_iff e tag .top .none).mp d (.unit, .inr .unit) ⟨emp, trivial⟩
  simp only [tag, Model.val, Model.var, Sum.inr_ne_inl] at h

example : Certificate (specs model) effects (.arr .unit .top .one)
        (realize model (branch tag active)) (realize model (branch tag silent)) .top ↔
    EqReg (.arr .unit .top .one)
        (realize model (branch tag active)) (realize model (branch tag silent)) .top :=
  complete equivariant noInvent w1 w2 spec_valid (fun _ _ _ _ h => h.elim)
    (fun _ => rfl) (both_split tag .top).1 (both_split tag .top).2

end Silmaril.SSA.AssertionFlowcharts.Divergence
