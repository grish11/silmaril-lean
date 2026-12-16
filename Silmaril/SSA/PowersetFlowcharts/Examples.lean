module

import Silmaril.SSA.PowersetFlowcharts.Contracts.Thms
import Silmaril.SSA.PowersetFlowcharts.Guard.Thms
import Silmaril.SSA.PowersetComparison.Limits.Thms
import Silmaril.SSA.AssertionCompleteness.Targets.Defs

/-! Public clients for Neel Krishnaswami's powerset question C3.
Use the existing countably infinite location space and Boolean cells. -/

namespace Silmaril.SSA.PowersetFlowcharts.Client

open _root_.SSA SSA.SepAlg AssertionPowerset Guard
open PowersetComparison.Bit (data)

example : AssertionCompleteness.unitActions (once data) ∧
    AssertionCompleteness.unitActions (twice data) :=
  ⟨⟨⟨rfl, rfl⟩, trivial⟩, ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, trivial⟩⟩

-- A freely varying call can occur in an unreachable loop exit.
example (K : Contract data.State Unit) (c : Beh data.State Unit) :
    (spec data K c).Proves (spec data K c).noSchemas false
      (.fix (.lam (A := .unit) (once data).wk) (.snd .stoup)) (spin [] (.arr .unit))
      (fun _ _ => {emp}) (fun _ _ => ∅) :=
  unused_exits (.lam (A := .unit) (once data).wk) .top _

-- Every action is admitted somewhere in the class.
example (c : Beh data.State Unit) : (spec data (keep Empty) c).Valid :=
  valid_empty data c

-- A single formula, interpreted in each model.
example (G : Type) (c : Beh data.State Unit) (v : (spec data (keep G) c).Valid) :
    (spec data (keep G) c).Equivalent (once data) (twice data)
      (fun _ _ => ⋃ _ : G, {emp}) (fun _ _ => {emp}) := by
  rw [← entry_keep]
  exact equivalent data (keep G) c v

example : ¬ PowersetFrame.Free (spec data (keep Unit) (ret ())) (fun _ _ _ _ => False)
    true (I := Unit) (once data) (twice data)
      (fun _ _ _ => entry (keep Unit)) (fun _ _ _ => {emp}) :=
  fun d => ((finite_iff data (0, false) true).mp d).false ()

-- Freezing the guard of the inhabited instance changes the validity question.
example : ¬ Varying (spec data (keep Unit) (ret ())) {none} (once data) (twice data)
    (fun _ _ => entry (keep Unit)) (fun _ _ => {emp}) := by
  intro h
  have d := varying_proves (fun f _ => valid_ret data Unit f)
    (by simp [once, Spec.uses]) (by simp [twice, Spec.uses]) h
  exact ((proves_iff data (0, false) true).mp d).false ()

end Silmaril.SSA.PowersetFlowcharts.Client
