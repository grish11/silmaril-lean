module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageDiv.Defs
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageFwd.Thms
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolStageDiv

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolStageDiv
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem stageDivOk_of {J₀ : Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
    {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}
    (hL : ∀ a, M.LocalAct a) (hTok : TokNamed sem)
    (hLeft : StageLeftOk M sem (Machine.namesPost J₀) J' sd c c' τ)
    (hFw : StageFwdOk M sem J₀ J' sd c c' τ) (hBk : StageBackDivOk M sem J₀ J' sd c c' τ) :
    StageDivOk M sem J₀ J' sd c c' τ :=
  proof_stageDivOk_of hL hTok hLeft hFw hBk

theorem stageFwdInfOk_of_fwd {J₀ : Set (A × Part 𝔸 W Fml)}
    {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)} {sd : Finset 𝔸}
    {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')}
    {τ : A → A'} (hFw : StageFwdOk M sem J₀ J' sd c c' τ) :
    StageFwdInfOk M sem J₀ J' sd c c' τ :=
  proof_stageFwdInfOk_of_fwd hFw

theorem stageSplitOk_of_fut {J₀ : Set (A × Part 𝔸 W Fml)}
    {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)} {sd : Finset 𝔸}
    {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')}
    {τ : A → A'} (hSp : StageSplitFutOk M sem J₀ J' sd c c' τ) :
    StageSplitOk M sem J₀ J' sd c c' τ :=
  proof_stageSplitOk_of_fut hSp

end

end SSA.V76b54c82.SC.Pool
