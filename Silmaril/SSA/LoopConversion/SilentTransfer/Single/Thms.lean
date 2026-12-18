module

public import Silmaril.SSA.LoopConversion.SilentTransfer.Descent.Thms
public import Silmaril.SSA.RAOpenRuns.Context.Thms
public import Silmaril.SSA.StandardClosedRuns.Institution.Thms
import Silmaril.SSA.Krishnaswami7f394f5c.Std.UnifStd.Thms

/-!
# Threaded loop simulation with one outcome of the conversion

Neel Krishnaswami proposed case (c) in SSA-v2, `notes/concurrent/ghost.md`
at `40205948`. These Silmaril corollaries apply his standard SC uniformity
theorem at `7f394f5c` to the earlier recording argument.
See [the notice](../../../../../NOTICES/KrishnaswamiSSA/README.md)
and [the guide](../../../../../docs/ssa/ssa-v2/comparisons/loop-single-outcome.md).
-/

public section

namespace SSA.LoopConversion.SilentTransfer

open Nom SepAlg Designated.SC Designated.Ref Labels
open Designated.SC.Std
open SSA.Std (sigD16)
open RunEffects.Judgment
open Silmaril.SSA.SeparationInstitution
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
  {Γ : Ctx sigD16} {ξ : Comp Γ} {l k m m' : sigD16.LTy}
  {L : LTyR (thr A).parts Γ l} {K : LTyR (thr A).parts Γ k}
  {J : LTyR (thr A).parts Γ m} {J' : LTyR (thr A).parts Γ m'}
  {e : CTm (thr A) Γ ξ l (.lab k)} {h : CTm (thr A) Γ ξ m' (.lab m)}
  {t : CTm (thr A) Γ ξ (.prod k m) (.lab m)} {u : CTm (thr A) Γ ξ (.prod k m') (.lab m')}
  (ve : CValidLab L e K) (vt : CValidLab (.prod K J) t J) (vu : CValidLab (.prod K J') u J')
  (vh : CValidLab J' h J) (ph : Private h) (ends : Terminates J h) (one : Single J h)
  (sq : UniformDer.Square (PoolOrders.SC.Std.poolEq A) K J J' t u h)

include ve vt vu vh ph ends one sq

/-- Move a terminating private conversion across the loop. Only the conversion
needs a unique result and final heap. Both rounds may lose names and leave children live. -/
theorem simulation_of_single :
    CEqLab (PoolOrders.SC.Std.poolEq A) L (.fix e t) (h.ssubst (.fix e u)) J :=
  simulation_of_unif ve vt vu vh ph ends one sq V7f394f5c.SC.Std.unif_std

/-- Both endpoints are valid on runs and agree on all five open SC observations. -/
theorem simulation_runs_of_single :
    CEqLabRuns (poolEqRuns A) L (.fix e t) (h.ssubst (.fix e u)) J :=
  PoolRelRuns.Lab.of_poolR (simulation_of_single ve vt vu vh ph ends one sq)

/-- The institutional label contract includes each environment and incoming value. -/
theorem simulation_contract_of_single :
    Native.Valid (StandardClosedRuns.Institution.labels (poolEqRuns A))
      (Native.contract (fun g => J.at g.1 g.2) (CTm.fix e t, h.ssubst (.fix e u)) (fun g => L.at g.1)) :=
  StandardClosedRuns.Institution.label_iff.mpr (simulation_runs_of_single ve vt vu vh ph ends one sq)

variable {Mem : Type} [NomSepAlg A Mem] (R : RAV.Over (model A).Mt Mem)

/-- Use `RAOpenRuns.Equation.holed` in open, run-typed programs.
The observer sees erased resources. -/
theorem simulation_ra_of_single :
    RAOpenRuns.Equation R (thr A).sem (Label.ty L J) ∅
      (Label.fill (.fix e t)) (Label.fill (h.ssubst (.fix e u))) := by
  have q := simulation_runs_of_single ve vt vu vh ph ends one sq
  exact RAOpenRuns.equation R (Label.valid_iff.mpr q.left) (Label.valid_iff.mpr q.right)
    (StandardClosedRuns.labelEquiv q)

/-- Closing tests start at a current owned view and compare deadlock, divergence
and returns with histories erased. The standard base actions satisfy I0. -/
theorem simulation_ra_closed_of_single :
    RARunContexts.CtxEq R (thr A).sem (Label.ty L J) ∅
      (Label.fill (.fix e t)) (Label.fill (h.ssubst (.fix e u))) :=
  (simulation_ra_of_single ve vt vu vh ph ends one sq R).closed
    (thr A).sem_smul (Model.mt_not_blocked not_blocked)

end SSA.LoopConversion.SilentTransfer
