module

public import Silmaril.SSA.AssertionFlowcharts.Divergence.Thms
public import Silmaril.SSA.AssertionFlowcharts.ActiveLoop.Thms
import Silmaril.Proofs.SSA.AssertionFlowcharts.Divergence.Branch

/-! The typing rule covers the C3 counterexample, including input-dependent tests. -/

public section

namespace Silmaril.SSA.AssertionFlowcharts.Divergence

open _root_.SSA Ref
open AssertionCompleteness (realize)
open ActiveLoop (sig model specs effects Exit active silent branch tested)

variable {Γ : Ctx sig} (v : Tm sig .pure Γ (.sum .unit .unit)) (P : Assn model Γ)

theorem both_split :
    Split (specs model) effects (realize model (branch v active)) P ∧
    Split (specs model) effects (realize model (branch v silent)) P :=
  Proofs.both_split v P

/-- Direct construction from typings, without assuming validity. -/
theorem branch_certificate (φ : Fx) :
    Certificate (specs model) effects (.arr .unit .top φ)
      (realize model (branch v active)) (realize model (branch v silent)) P :=
  Proofs.repair v P φ

theorem tested_certificate :
    Certificate (specs model) effects (.arr .unit .top .none)
      (realize model (tested active)) (realize model (tested silent)) P :=
  branch_certificate (Tm.pop (S := sig) () .unit) P .none

end Silmaril.SSA.AssertionFlowcharts.Divergence
