module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageEq.Thms
public import Silmaril.SSA.KrishnaswamiSoundRuns.Std.SoundRunsOrder.Defs

/- Neel Krishnaswami · SSA-v2 · SC/Std/UnifStage
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Std

open Nom SepAlg _root_.SSA.Designated.Ref
open scoped Pointwise ProdAlg
open _root_.SSA.Designated.SC.Std (model poolEqRuns thr)

section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem proof_unif_std_of_stage
    (hSI : ∀ {X Y Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
      (J₀ : Set (X × Part 𝔸 (Heap 𝔸) (thr 𝔸).Fml))
      (J' : Finset 𝔸 → Set (Z × Part 𝔸 (Heap 𝔸) (thr 𝔸).Fml))
      (sd : Finset 𝔸) (c : X → (thr 𝔸).Tr (Y ⊕ X)) (c' : Z → (thr 𝔸).Tr (Y ⊕ Z)) (τ : X → Z),
      Pool.StageInfOk (model 𝔸).Mt (thr 𝔸).sem J₀ J' sd c c' τ)
    (hSD : ∀ {X Y Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
      (J₀ : Set (X × Part 𝔸 (Heap 𝔸) (thr 𝔸).Fml))
      (J' : Finset 𝔸 → Set (Z × Part 𝔸 (Heap 𝔸) (thr 𝔸).Fml))
      (sd : Finset 𝔸) (c : X → (thr 𝔸).Tr (Y ⊕ X)) (c' : Z → (thr 𝔸).Tr (Y ⊕ Z)) (τ : X → Z),
      Pool.StageDivOk (model 𝔸).Mt (thr 𝔸).sem J₀ J' sd c c' τ) :
    (poolEqRuns 𝔸).Unif :=
  EqSemRuns.pool_unif_of_stage (thr 𝔸) SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 hSI hSD

end

end SSA.V76b54c82.SC.Std
