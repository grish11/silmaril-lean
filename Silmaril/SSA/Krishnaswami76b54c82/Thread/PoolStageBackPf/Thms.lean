module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageAbsorbPf.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageBack.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageLinkPf.Thms
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolStageBackPf

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolStageBackPf
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazy Env.lazyOf Env.rest LzThr)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem bk_lzThr_mono {E₁ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₁.Q] {G : Finset 𝔸}
    {Rs Rs' : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    (hR : ∀ z r u, Rs z r u → Rs' z r u) {x x' : LzSt 𝔸 S W Fml Y E₁.Q} {B N : Finset 𝔸}
    {l : MvLbl 𝔸 W Fml (Y ⊕ A')} (h : LzThr M sem E₁ G Rs x B N l x') :
    LzThr M sem E₁ G Rs' x B N l x' :=
  proof_bk_lzThr_mono hR h

theorem bk_rest_move_mono {E₁ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₁.Q] {G : Finset 𝔸}
    {hid : E₁.Q → Finset 𝔸} {F : E₁.Q → Prop}
    {Rs Rs' : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    (hR : ∀ z r u, Rs z r u → Rs' z r u) {x x' : LzSt 𝔸 S W Fml Y E₁.Q} {B N : Finset 𝔸}
    {l : MvLbl 𝔸 W Fml (Y ⊕ A')} {acc : Bool}
    (h : (Env.rest M sem E₁ G hid Rs F).move x B N l acc x') :
    (Env.rest M sem E₁ G hid Rs' F).move x B N l acc x' :=
  proof_bk_rest_move_mono hR h

theorem bk_lazy_move_mono {E₁ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₁.Q] {G : Finset 𝔸}
    {hid : E₁.Q → Finset 𝔸} {F : E₁.Q → Prop}
    {Rs Rs' : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    (hR : ∀ z r u, Rs z r u → Rs' z r u) {y y' : (Env.lazy M sem E₁ G hid Rs F).Q} {B N : Finset 𝔸}
    {l : MvLbl 𝔸 W Fml (Y ⊕ A')} {acc : Bool}
    (h : (Env.lazy M sem E₁ G hid Rs F).move y B N l acc y') :
    (Env.lazy M sem E₁ G hid Rs' F).move y B N l acc y' :=
  proof_bk_lazy_move_mono hR h

theorem bk_lazyOf_part {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} {F : E.Q → Prop}
    {Rs Rs' : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    (y : (Env.lazyOf M sem E G Rs F).Q) :
    (Env.lazyOf M sem E G Rs F).part y =
      (Env.lazyOf M sem E G Rs' F).part y :=
  proof_bk_lazyOf_part y

theorem bk_lazyOf_reach_mono {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} {F : E.Q → Prop}
    {Rs Rs' : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    (hR : ∀ z r u, Rs z r u → Rs' z r u)
    {u v : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q}
    (h : (sys M sem (Env.lazyOf M sem E G Rs F)).Reach u v) :
    (sys M sem (Env.lazyOf M sem E G Rs' F)).Reach u v :=
  proof_bk_lazyOf_reach_mono hR h

theorem bk_reach_names {X : Type u} [Nominal 𝔸 X] {E' : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E'.Q]
    {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E'.Q} (h : (sys M sem E').Reach u v) : u.1 ⊆ v.1 :=
  proof_bk_reach_names h

theorem bk_reach_gone {X : Type u} [Nominal 𝔸 X] {E' : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E'.Q]
    {t : 𝔸} {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E'.Q} (h : (sys M sem E').Reach u v)
    (ht : t ∈ u.1) (hp : t ∉ u.2.1.pool.dom ∪ u.2.1.out.dom) :
    t ∈ v.1 ∧ t ∉ v.2.1.pool.dom ∪ v.2.1.out.dom :=
  proof_bk_reach_gone h ht hp

theorem bk_after {J₀ : Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
    {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}
    {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} {F : E.Q → Prop}
    {D₂ : Finset 𝔸}
    {σ₂ : Cfg 𝔸 S W Fml (Y ⊕ A')} {x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    (h : BkAfterCont M sem J₀ J' sd c c' τ E G F D₂ σ₂ x₁) :
    ∃ t : 𝔸, t ∈ D₂ ∧ t ∉ σ₂.pool.dom ∪ σ₂.out.dom ∧
      ∀ v, (sys M sem (Env.lazyOf M sem E G (RsOf G (Machine.namesPost J₀) c τ)
          F)).Reach (D₂, σ₂, Sum.inl x₁) v →
        OkAt M sem (fun D => sumPost Set.univ (J' D)) (fun _ => ∅) t v.1 v.2.1 :=
  proof_bk_after h

theorem backOutOk {J₀ : Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
    {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'} :
    BackOutOk M sem J₀ J' sd c c' τ :=
  proof_backOutOk

theorem backSafeOk {J₀ : Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
    {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'} :
    BackSafeOk M sem J₀ J' sd c c' τ :=
  proof_backSafeOk

theorem stageBackInfOk {J₀ : Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
    {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}
    (hL : ∀ a, M.LocalAct a) (hTok : TokNamed sem)
    (hBH : ∀ (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸), E.Named G →
      sd ⊆ G →
      (∀ (q : E.Q) (B N : Finset 𝔸) (l : MvLbl 𝔸 W Fml Y) (acc : Bool) (q' : E.Q),
        E.move q B N l acc q' → N = B) →
      ∃ (own : W → Finset 𝔸), BackHyp M sem E own G) :
    StageBackInfOk M sem J₀ J' sd c c' τ :=
  proof_stageBackInfOk hL hTok hBH

end

end SSA.V76b54c82.SC.Pool
