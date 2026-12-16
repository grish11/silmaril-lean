module

public import Silmaril.SSA.FairPools.Spin.Defs
import Silmaril.Proofs.SSA.FairPools.Spin.Labels

/-!
# Fairness and starvation in Neel Krishnaswami's concurrent SSA

Stage 9 of *ssa-v2*, fork plan §§4, 7. The hypotheses on thread
selection and observation of memory are independent.
-/

public section

namespace SSA.FairPools.Spin
open Nom RAModelBridge RAModelBridge.Spin
noncomputable section
variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {root : A} {c d : State A X} {i : Thr A} {B : Finset A} {p : Trace root X}

/-- Labels refine Stage 8 without changing any step or its fresh names. -/
theorem step_iff : RAModelBridge.Spin.Step root c B d ↔ ∃ i v, Tick root c i B d v :=
  Proofs.step

theorem advance_iff : Advance root c B d ↔ ∃ i, Takes root c i B d :=
  Proofs.advance

theorem retry_iff : Retry root c ↔ ∃ i ℓ r, Miss c i ℓ r :=
  Proofs.retry

theorem Miss.stale {ℓ : A} {r : ℕ} {w} (hm : Miss c i ℓ r)
    (hw : c.words.val ℓ = some w) (hf : w.state = .free) : r < w.past.tick :=
  Proofs.stale hm hw hf

theorem Trace.latest.propagates (h : p.latest) : p.propagates :=
  Proofs.propagates h

end
end SSA.FairPools.Spin
