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

/- Neel Krishnaswami · SSA-v2 · SC/Std/UnifHalves
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Std

open Nom SepAlg _root_.SSA.Designated.Ref
open scoped Pointwise ProdAlg
open _root_.SSA.Designated (Ref.Model.mt_localAct)
open _root_.SSA.Designated.SC.Std (model poolEqRuns thr)
open _root_.SSA.Std (tokNamed)
open _root_.SSA.V77bedd6d.SC (Pool.givenChainOk)

section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem proof_stageBackInfOk_std {X Y Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
    (J₀ : Set (X × Part 𝔸 (Heap 𝔸) (thr 𝔸).Fml))
    (J' : Finset 𝔸 → Set (Z × Part 𝔸 (Heap 𝔸) (thr 𝔸).Fml))
    (sd : Finset 𝔸) (c : X → (thr 𝔸).Tr (Y ⊕ X)) (c' : Z → (thr 𝔸).Tr (Y ⊕ Z)) (τ : X → Z) :
    Pool.StageBackInfOk (model 𝔸).Mt (thr 𝔸).sem J₀ J' sd c c' τ :=
  Pool.stageBackInfOk (fun a => Ref.Model.mt_localAct SSA.Std.localActD16 Heap.w1 a) (tokNamed 𝔸)
    (fun _ _ _ hN _ _ => ⟨Heap.dom, backHyp_std hN⟩)

theorem proof_unif_std_of_fwd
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
  unif_std_of_stage
    (fun J₀ J' sd c c' τ =>
      Pool.stageInfOk_of (fun a => Ref.Model.mt_localAct SSA.Std.localActD16 Heap.w1 a) (tokNamed 𝔸)
        (hFw J₀ J' sd c c' τ) (proof_stageBackInfOk_std J₀ J' sd c c' τ))
    hSD

theorem proof_unif_std_of_halves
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
  proof_unif_std_of_fwd
    (fun J₀ J' sd c c' τ => Pool.stageFwdInfOk_of_fwd (hFw J₀ J' sd c c' τ))
    (fun J₀ J' sd c c' τ =>
      Pool.stageDivOk_of (fun a => Ref.Model.mt_localAct SSA.Std.localActD16 Heap.w1 a) (tokNamed 𝔸)
        Pool.stageLeftOk (hFw J₀ J' sd c c' τ) (hBk J₀ J' sd c c' τ))

theorem proof_stageFwdOk_std {X Y Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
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
  Pool.stageFwdOk_of
    (fun _ _ _ hN _ _ => ⟨Heap.dom, backHyp_std hN, pEHyp_std, Pool.givenChainOk,
      fun E' _ G' Rs' F' Jr' =>
        ⟨Pool.fwdStepOk E' Heap.dom G' Rs' F' _ _ Jr', hMove E' G' Rs' F' Jr'⟩⟩)
    hRun Pool.stageSplitFutOk Pool.stageRealOk (Pool.fwdContInlOk _ _)

theorem proof_stageBackDivOk_std {X Y Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
    (J₀ : Set (X × Part 𝔸 (Heap 𝔸) (thr 𝔸).Fml))
    (J' : Finset 𝔸 → Set (Z × Part 𝔸 (Heap 𝔸) (thr 𝔸).Fml))
    (sd : Finset 𝔸) (c : X → (thr 𝔸).Tr (Y ⊕ X)) (c' : Z → (thr 𝔸).Tr (Y ⊕ Z)) (τ : X → Z) :
    Pool.StageBackDivOk (model 𝔸).Mt (thr 𝔸).sem J₀ J' sd c c' τ :=
  Pool.stageBackDivOk (fun a => Ref.Model.mt_localAct SSA.Std.localActD16 Heap.w1 a) (tokNamed 𝔸)
    (fun _ _ _ hN _ _ => ⟨Heap.dom, backHyp_std hN⟩)

theorem proof_unif_std_of_run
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
  proof_unif_std_of_halves
    (fun J₀ J' sd c c' τ =>
      proof_stageFwdOk_std J₀ J' sd c c' τ (hMove c τ) (hRun J₀ J' sd c c' τ))
    (fun J₀ J' sd c c' τ => proof_stageBackDivOk_std J₀ J' sd c c' τ)

theorem proof_unif_std_of_keep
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
  proof_unif_std_of_run
    (fun c τ E _ G Rs F Jr => Pool.fwdMoveOk E Heap.dom G Rs F (Sum.map id τ) (Tree.go c) Jr)
    (fun J₀ J' sd c c' τ m E _ own G F => Pool.fwdRunOk_of (hK J₀ J' sd c c' τ m E own G F))

end

end SSA.V76b54c82.SC.Std
