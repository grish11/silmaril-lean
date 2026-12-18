module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KI2Kn.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KFirst.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KFirstDk.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KCopy.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KSideTok.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KPre.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KCutK.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KPriv.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KBegs.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KCarryA.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KCarryC.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KCarryCore.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KCarryK.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KCarryKS.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KCarryL.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KCarryN.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KCut.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KI2Alpha.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KI3Begin.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KI3Dark.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KI5.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KI6.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KLinkMv.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KMoveFrLag.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KMoveFrThr.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KClose
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem proof_s4StepFrOk : S4StepFrOk M sem E own G Rs F Jr J J' sd c c' τ :=
  s4StepFrOk_of sfRealOk (sfOpqEarlyOk F c) frLinkMvOk

theorem proof_s4CarryCore : S4CarryCoreOk M sem E own G Rs F Jr J J' sd c c' τ :=
  s4CarryCoreOk s4LibShownOk (s4CarryChainOk s4LibShownOk (s4NoExpSubOk s4LibShownOk))
    s4TakeSideOk

theorem proof_s4CarryOk' : S4CarryOk' M sem E own G Rs F Jr J J' sd c c' τ :=
  s4CarryOk'_of s4OwnBackOk s4EnvLaterOk proof_s4CarryCore

theorem proof_s4CarryKOk' : S4CarryKOk' M sem E own G Rs F Jr J J' sd c c' τ :=
  s4CarryKOk'_of s4OwnBackOk (s4EnvStageOk s4OwnBackOk s4EnvLaterOk) proof_s4CarryCore

theorem proof_s4DkI5 : S4DkI5Ok M sem E own G Rs F Jr J J' sd c c' τ :=
  s4DkI5Ok olKeepMvOk

theorem proof_s4DkI6 : S4DkI6Ok M sem E own G Rs F Jr J J' sd c c' τ :=
  s4DkI6Ok olKeepMvOk

theorem proof_s4BegsFr : S4BegsFrOk M sem E own G Rs F Jr J J' sd c c' τ :=
  s4BegsFrOk frLinkMvOk

theorem proof_s4DkI4 : S4DkI4Ok M sem E own G Rs F Jr J J' sd c c' τ :=
  s4DkI4Ok_of s4ChRealOk s4ChAcqOk proof_s4CarryOk' proof_s4CarryKOk'

theorem proof_s4DkI3 : S4DkI3Ok M sem E own G Rs F Jr J J' sd c c' τ :=
  s4DkI3Ok_of i3StDarkOk i3MvSideOk i3BeginOk

theorem proof_s4DkI2Ok' (hA : I2AlphaOk sem M own G c τ)
    (hB : I2BeginOk sem M E own G Rs F Jr J J' sd c c' τ) :
    S4DkI2Ok M sem E own G Rs F Jr J J' sd c c' τ :=
  s4DkI2Ok i3StDarkOk i3MvSideOk hA hB

theorem proof_s4MoveFr : S4MoveFrOk M sem E own G Rs F Jr J J' sd c c' τ :=
  s4MoveFrOk_of (mfRealOk mfrRdThrOk mfrRdEnvLagOk) mfContRealOk
    (mf_contLinkOk_of mfRetLinkOk frLinkMvOk) frLinkMvOk

theorem proof_s4DkI2Ok'' (hB : I2BeginOk sem M E own G Rs F Jr J J' sd c c' τ) :
    S4DkI2Ok M sem E own G Rs F Jr J J' sd c c' τ :=
  proof_s4DkI2Ok' i2AlphaOk hB

theorem proof_s4DkI2 : S4DkI2Ok M sem E own G Rs F Jr J J' sd c c' τ :=
  proof_s4DkI2Ok'' (i2BeginOk i2StageKnOk)

theorem proof_s4KeepOk : S4KeepOk M sem E own G Rs F Jr J J' sd c c' τ :=
  s4KeepOk_of_tree s4FirstFrOk s4FirstDkOk s4FirstCutOk s4StepCopyOk proof_s4StepFrOk s4MoveHypOk
    proof_s4BegsFr proof_s4MoveFr s4CutOk proof_s4DkI2 proof_s4DkI3 proof_s4DkI5 proof_s4DkI6 proof_s4DkI4 s4DkPriv s4DkPreOk

end

end SSA.V7f394f5c.SC.Pool
