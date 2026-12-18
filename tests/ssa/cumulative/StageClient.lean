module

import Silmaril.SSA.KrishnaswamiCurrent.Thms
import Silmaril.SSA.StageBatch.Thms
import Silmaril.SSA.StageDemand.Heap.Thms
import Silmaril.SSA.StageForward.Thms
import Silmaril.SSA.StageLink.Thms

/-! Independent and cumulative results at their respective names. -/

#check SSA.Pool.StageLink.feedback
#check SSA.Pool.StageBatch.eventually_inf
#check SSA.Pool.StageDemand.Example.not_batchProgress
#check SSA.Pool.StageForward.alternative
#check SSA.Vf590ad4c.SC.Pool.FwdAt.iff_previous
#check SSA.V76b54c82.SC.Pool.BackLib.iff_previous
#check SSA.V76b54c82.SC.Pool.PreStart.iff_previous
#check SSA.V76b54c82.SC.Pool.FwdAt.previous
#check SSA.V76b54c82.SC.Pool.FwdMoveTo.previous
#check SSA.V76b54c82.SC.Pool.s4KeepOk_of_tree
#check SSA.V76b54c82.SC.Pool.s4MoveHypOk_of
#check SSA.V76b54c82.SC.Std.stageBackDivOk_std
#check SSA.V76b54c82.SC.Std.stageBackInfOk_std
#check SSA.V76b54c82.SC.Std.unif_std_of_run
#check SSA.V76b54c82.SC.Std.unif_std_of_forward_runs
#check SSA.V76b54c82.SC.Std.unif_std_of_keep

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg

universe u
variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 Y] [Nominal 𝔸 Z] [Nominal 𝔸 Zr]

/-- Both S3 propositions retain their own transition guards. -/
private theorem guarded (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FwdStepOk M sem E own G Rs F τz d Jr ∧ FwdMoveOk M sem E own G Rs F τz d Jr :=
  ⟨fwdStepOk E own G Rs F τz d Jr, fwdMoveOk E own G Rs F τz d Jr⟩

end SSA.V76b54c82.SC.Pool
