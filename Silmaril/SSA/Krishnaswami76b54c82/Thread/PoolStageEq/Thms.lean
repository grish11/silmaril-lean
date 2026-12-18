module

public import Silmaril.SSA.KrishnaswamiFixUnifRuns.Conc.EqUnifRuns.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageUnif.Thms
public import Silmaril.SSA.KrishnaswamiFixUnifRuns.Thread.PoolValidStart.Defs
public import Silmaril.SSA.KrishnaswamiLoopRuns.Conc.EqPoolRuns.Thms
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolStageEq

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolStageEq
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.EqSemRuns

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC (EqSemRuns.pool)
open _root_.SSA.Designated.Ref

section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

theorem pool_unif_of_stage (T : ThrModel I.toInterpretation 𝒩)
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hSI : ∀ {X Y Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
      (J₀ : Set (X × Part 𝔸 W T.Fml)) (J' : Finset 𝔸 → Set (Z × Part 𝔸 W T.Fml))
      (sd : Finset 𝔸) (c : X → T.Tr (Y ⊕ X)) (c' : Z → T.Tr (Y ⊕ Z)) (τ : X → Z),
      Pool.StageInfOk I.Mt T.sem J₀ J' sd c c' τ)
    (hSD : ∀ {X Y Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
      (J₀ : Set (X × Part 𝔸 W T.Fml)) (J' : Finset 𝔸 → Set (Z × Part 𝔸 W T.Fml))
      (sd : Finset 𝔸) (c : X → T.Tr (Y ⊕ X)) (c' : Z → T.Tr (Y ⊕ Z)) (τ : X → Z),
      Pool.StageDivOk I.Mt T.sem J₀ J' sd c c' τ) :
    (EqSemRuns.pool T hE hI hW1 hL).Unif :=
  proof_pool_unif_of_stage T hE hI hW1 hL hSI hSD

end

end SSA.V76b54c82.SC.EqSemRuns
