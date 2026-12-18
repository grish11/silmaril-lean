module

public import Silmaril.SSA.Krishnaswami76b54c82.Std.StageHyp.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Std.UnifStage.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdMove.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdOutInl.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdStep.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4K.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageBackDiv.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageFwdF.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageLeftPf.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageRealPf.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageSplitPf.Thms
public import Silmaril.SSA.KrishnaswamiForwardGuard.Thread.PoolLazyS4Chain.Thms
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Std.UnifHalves

/- Neel Krishnaswami · SSA-v2 · SC/Std/UnifHalves
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Std

open Nom SepAlg _root_.SSA.Designated.Ref
open scoped Pointwise ProdAlg
open _root_.SSA.Designated.SC.Std (model poolEqRuns thr)

section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- Backward infinite-stage obligation on the standard SC heap. -/
theorem stageBackInfOk_std {X Y Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
    (J₀ : Set (X × Part 𝔸 (Heap 𝔸) (thr 𝔸).Fml))
    (J' : Finset 𝔸 → Set (Z × Part 𝔸 (Heap 𝔸) (thr 𝔸).Fml))
    (sd : Finset 𝔸) (c : X → (thr 𝔸).Tr (Y ⊕ X)) (c' : Z → (thr 𝔸).Tr (Y ⊕ Z)) (τ : X → Z) :
    Pool.StageBackInfOk (model 𝔸).Mt (thr 𝔸).sem J₀ J' sd c c' τ :=
  proof_stageBackInfOk_std J₀ J' sd c c' τ

theorem unif_std_of_fwd
    (hFw : ∀ {X Y Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
      (J₀ : Set (X × Part 𝔸 (Heap 𝔸) (thr 𝔸).Fml))
      (J' : Finset 𝔸 → Set (Z × Part 𝔸 (Heap 𝔸) (thr 𝔸).Fml))
      (sd : Finset 𝔸) (c : X → (thr 𝔸).Tr (Y ⊕ X)) (c' : Z → (thr 𝔸).Tr (Y ⊕ Z)) (τ : X → Z),
      Pool.StageFwdInfOk (model 𝔸).Mt (thr 𝔸).sem J₀ J' sd c c' τ)
    (hSD : ∀ {X Y Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
      (J₀ : Set (X × Part 𝔸 (Heap 𝔸) (thr 𝔸).Fml))
      (J' : Finset 𝔸 → Set (Z × Part 𝔸 (Heap 𝔸) (thr 𝔸).Fml))
      (sd : Finset 𝔸) (c : X → (thr 𝔸).Tr (Y ⊕ X)) (c' : Z → (thr 𝔸).Tr (Y ⊕ Z)) (τ : X → Z),
      Pool.StageDivOk (model 𝔸).Mt (thr 𝔸).sem J₀ J' sd c c' τ) :
    (poolEqRuns 𝔸).Unif :=
  proof_unif_std_of_fwd hFw hSD

theorem unif_std_of_halves
    (hFw : ∀ {X Y Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
      (J₀ : Set (X × Part 𝔸 (Heap 𝔸) (thr 𝔸).Fml))
      (J' : Finset 𝔸 → Set (Z × Part 𝔸 (Heap 𝔸) (thr 𝔸).Fml))
      (sd : Finset 𝔸) (c : X → (thr 𝔸).Tr (Y ⊕ X)) (c' : Z → (thr 𝔸).Tr (Y ⊕ Z)) (τ : X → Z),
      Pool.StageFwdOk (model 𝔸).Mt (thr 𝔸).sem J₀ J' sd c c' τ)
    (hBk : ∀ {X Y Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
      (J₀ : Set (X × Part 𝔸 (Heap 𝔸) (thr 𝔸).Fml))
      (J' : Finset 𝔸 → Set (Z × Part 𝔸 (Heap 𝔸) (thr 𝔸).Fml))
      (sd : Finset 𝔸) (c : X → (thr 𝔸).Tr (Y ⊕ X)) (c' : Z → (thr 𝔸).Tr (Y ⊕ Z)) (τ : X → Z),
      Pool.StageBackDivOk (model 𝔸).Mt (thr 𝔸).sem J₀ J' sd c c' τ) :
    (poolEqRuns 𝔸).Unif :=
  proof_unif_std_of_halves hFw hBk

theorem stageFwdOk_std {X Y Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
    (J₀ : Set (X × Part 𝔸 (Heap 𝔸) (thr 𝔸).Fml))
    (J' : Finset 𝔸 → Set (Z × Part 𝔸 (Heap 𝔸) (thr 𝔸).Fml))
    (sd : Finset 𝔸) (c : X → (thr 𝔸).Tr (Y ⊕ X)) (c' : Z → (thr 𝔸).Tr (Y ⊕ Z)) (τ : X → Z)
    (hMove : ∀ (E : Pool.Env 𝔸 (Heap 𝔸) (thr 𝔸).Fml Y) [MulAction (FinPerm 𝔸) E.Q]
      (G : Finset 𝔸) (Rs : Y ⊕ Z → Part 𝔸 (Heap 𝔸) (thr 𝔸).Fml → (thr 𝔸).Tr Y → Prop)
      (F : E.Q → Prop) (Jr : Y ⊕ X → Part 𝔸 (Heap 𝔸) (thr 𝔸).Fml → Prop),
      Pool.FwdMoveOk (model 𝔸).Mt (thr 𝔸).sem E Heap.dom G Rs F (Sum.map id τ) (Tree.go c) Jr)
    (hRun : ∀ (m : ℕ) (E : Pool.Env 𝔸 (Heap 𝔸) (thr 𝔸).Fml Y) [MulAction (FinPerm 𝔸) E.Q]
      (own : Heap 𝔸 → Finset 𝔸) (G : Finset 𝔸) (F : E.Q → Prop),
      Pool.FwdRunOk (model 𝔸).Mt (thr 𝔸).sem E own G
        (Pool.RsOf G (Machine.namesPost J₀) c τ) F (Pool.JrOf G (Machine.namesPost J₀))
        (Machine.namesPost J₀) J' sd (Tree.rounds c (m + 1)) (Tree.rounds c' (m + 1)) τ) :
    Pool.StageFwdOk (model 𝔸).Mt (thr 𝔸).sem J₀ J' sd c c' τ :=
  proof_stageFwdOk_std J₀ J' sd c c' τ hMove hRun

/-- Backward marked-divergence obligation on the standard SC heap. -/
theorem stageBackDivOk_std {X Y Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
    (J₀ : Set (X × Part 𝔸 (Heap 𝔸) (thr 𝔸).Fml))
    (J' : Finset 𝔸 → Set (Z × Part 𝔸 (Heap 𝔸) (thr 𝔸).Fml))
    (sd : Finset 𝔸) (c : X → (thr 𝔸).Tr (Y ⊕ X)) (c' : Z → (thr 𝔸).Tr (Y ⊕ Z)) (τ : X → Z) :
    Pool.StageBackDivOk (model 𝔸).Mt (thr 𝔸).sem J₀ J' sd c c' τ :=
  proof_stageBackDivOk_std J₀ J' sd c c' τ

/-- Standard SC loop uniformity conditional on forward run progress
at all the indicated positive batch widths and markings. -/
theorem unif_std_of_run
    (hMove : ∀ {X Y Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
      (c : X → (thr 𝔸).Tr (Y ⊕ X)) (τ : X → Z)
      (E : Pool.Env 𝔸 (Heap 𝔸) (thr 𝔸).Fml Y) [MulAction (FinPerm 𝔸) E.Q]
      (G : Finset 𝔸) (Rs : Y ⊕ Z → Part 𝔸 (Heap 𝔸) (thr 𝔸).Fml → (thr 𝔸).Tr Y → Prop)
      (F : E.Q → Prop) (Jr : Y ⊕ X → Part 𝔸 (Heap 𝔸) (thr 𝔸).Fml → Prop),
      Pool.FwdMoveOk (model 𝔸).Mt (thr 𝔸).sem E Heap.dom G Rs F (Sum.map id τ) (Tree.go c) Jr)
    (hRun : ∀ {X Y Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
      (J₀ : Set (X × Part 𝔸 (Heap 𝔸) (thr 𝔸).Fml))
      (J' : Finset 𝔸 → Set (Z × Part 𝔸 (Heap 𝔸) (thr 𝔸).Fml))
      (sd : Finset 𝔸) (c : X → (thr 𝔸).Tr (Y ⊕ X)) (c' : Z → (thr 𝔸).Tr (Y ⊕ Z)) (τ : X → Z)
      (m : ℕ) (E : Pool.Env 𝔸 (Heap 𝔸) (thr 𝔸).Fml Y) [MulAction (FinPerm 𝔸) E.Q]
      (own : Heap 𝔸 → Finset 𝔸) (G : Finset 𝔸) (F : E.Q → Prop),
      Pool.FwdRunOk (model 𝔸).Mt (thr 𝔸).sem E own G
        (Pool.RsOf G (Machine.namesPost J₀) c τ) F (Pool.JrOf G (Machine.namesPost J₀))
        (Machine.namesPost J₀) J' sd (Tree.rounds c (m + 1)) (Tree.rounds c' (m + 1)) τ) :
    (poolEqRuns 𝔸).Unif :=
  proof_unif_std_of_run hMove hRun

/-- Silmaril specialization of Krishnaswami's `unif_std_of_run`.
Guarded moves supply its first argument. The run hypothesis still ranges
over every indicated positive batch width, ownership function and marking. -/
theorem unif_std_of_forward_runs
    (hRun : ∀ {X Y Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
      (J₀ : Set (X × Part 𝔸 (Heap 𝔸) (thr 𝔸).Fml))
      (J' : Finset 𝔸 → Set (Z × Part 𝔸 (Heap 𝔸) (thr 𝔸).Fml))
      (sd : Finset 𝔸) (c : X → (thr 𝔸).Tr (Y ⊕ X)) (c' : Z → (thr 𝔸).Tr (Y ⊕ Z)) (τ : X → Z)
      (m : ℕ) (E : Pool.Env 𝔸 (Heap 𝔸) (thr 𝔸).Fml Y) [MulAction (FinPerm 𝔸) E.Q]
      (own : Heap 𝔸 → Finset 𝔸) (G : Finset 𝔸) (F : E.Q → Prop),
      Pool.FwdRunOk (model 𝔸).Mt (thr 𝔸).sem E own G
        (Pool.RsOf G (Machine.namesPost J₀) c τ) F (Pool.JrOf G (Machine.namesPost J₀))
        (Machine.namesPost J₀) J' sd (Tree.rounds c (m + 1)) (Tree.rounds c' (m + 1)) τ) :
    (poolEqRuns 𝔸).Unif :=
  unif_std_of_run
    (fun c τ E _ G Rs F Jr => Pool.fwdMoveOk E Heap.dom G Rs F (Sum.map id τ) (Tree.go c) Jr)
    hRun

/-- Standard SC loop uniformity conditional on stage preservation at
the indicated instantiations. The general preservation claim has
reported counterexamples. This theorem does not prove its premise. -/
theorem unif_std_of_keep
    (hK : ∀ {X Y Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
      (J₀ : Set (X × Part 𝔸 (Heap 𝔸) (thr 𝔸).Fml))
      (J' : Finset 𝔸 → Set (Z × Part 𝔸 (Heap 𝔸) (thr 𝔸).Fml))
      (sd : Finset 𝔸) (c : X → (thr 𝔸).Tr (Y ⊕ X)) (c' : Z → (thr 𝔸).Tr (Y ⊕ Z)) (τ : X → Z)
      (m : ℕ) (E : Pool.Env 𝔸 (Heap 𝔸) (thr 𝔸).Fml Y) [MulAction (FinPerm 𝔸) E.Q]
      (own : Heap 𝔸 → Finset 𝔸) (G : Finset 𝔸) (F : E.Q → Prop),
      Pool.S4KeepOk (model 𝔸).Mt (thr 𝔸).sem E own G
        (Pool.RsOf G (Machine.namesPost J₀) c τ) F (Pool.JrOf G (Machine.namesPost J₀))
        (Machine.namesPost J₀) J' sd (Tree.rounds c (m + 1)) (Tree.rounds c' (m + 1)) τ) :
    (poolEqRuns 𝔸).Unif :=
  proof_unif_std_of_keep hK

end

end SSA.V76b54c82.SC.Std
