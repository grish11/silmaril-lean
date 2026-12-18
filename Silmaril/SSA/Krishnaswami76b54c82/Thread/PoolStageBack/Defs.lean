module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageLink.Defs
public import Silmaril.SSA.KrishnaswamiDetThruAll.Thread.DetThruSeq.Defs
public import Silmaril.SSA.KrishnaswamiUnifForward.Thread.PoolLazyFwd.Shared.Defs

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolStageBack
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt tk)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt LzSt.start SafeActs)
open _root_.SSA.Vb0560279.SC.Pool (Cfg.idle)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf LzThr)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

def BkAfterCont (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (J₀ : Set (A × Part 𝔸 W Fml)) (J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)) (sd : Finset 𝔸)
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A'))
    (τ : A → A') (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸)
    (F : E.Q → Prop)
    (D₂ : Finset 𝔸) (σ₂ : Cfg 𝔸 S W Fml (Y ⊕ A'))
    (x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) : Prop :=
  UnifHypR M sem (Machine.namesPost J₀) J' sd c c' τ ∧ E.Named G ∧ sd ⊆ G ∧
  (∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q)) ∧
  ∃ (D : Finset 𝔸) (T : Tbl 𝔸 W Fml) (t : 𝔸) (a : A) (p : Part 𝔸 W Fml) (ot : Option Fml)
    (o : LibSt 𝔸 S W Fml Y E.Q) (n : ℕ) (D₁ : Finset 𝔸) (σ₁ : Cfg 𝔸 S W Fml (Y ⊕ A'))
    (g₁ z₀ : Part 𝔸 W Fml) (o₁ : LibSt 𝔸 S W Fml Y E.Q) (sn₁ B : Finset 𝔸) (s : 𝔸)
    (z : Y ⊕ A') (r : Part 𝔸 W Fml) (tk : Option Fml),
    LFirst M sem E F G D T t p ot o ∧ (a, p) ∈ Machine.namesPost J₀ D ∧
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) ∧
    (sys M sem (Env.goOn M sem E F (Tree.go c'))).Reach
      (D, Cfg.one T t (Tree.rounds c' n (τ a)) p ot,
        ((Cfg.idle : Cfg 𝔸 S W Fml Y), (Env.liberal M sem E F).part o, o))
      (D₁, σ₁, ((Cfg.idle : Cfg 𝔸 S W Fml Y), g₁, o₁)) ∧
    PreStart M sem E G (RsOf G (Machine.namesPost J₀) c τ) F D₁ σ₁ g₁ o₁ sn₁ ∧
    FitsAt sem σ₁ g₁ z₀ ∧
    LzThr M sem (Env.liberal M sem E F) G (RsOf G (Machine.namesPost J₀) c τ)
      (LzSt.start S Y g₁ o₁ sn₁) B B (.cont s z r tk) x₁ ∧
    Move sem σ₁ g₁ (.cont s z r tk) σ₂ (shown x₁) ∧
    D₂ = D₁ ∪ B ∪ supp (𝔸 := 𝔸) z₀.1 ∧
    (sys M sem (Env.lazyOf M sem E G (RsOf G (Machine.namesPost J₀) c τ) F)).Reach
      (D, Cfg.one T t (Tree.rounds c' n (τ a)) p ot,
        Sum.inl (LzSt.start S Y ((Env.liberal M sem E F).part o) o D))
      (D₂, σ₂, Sum.inl x₁)

def BackOutOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (J₀ : Set (A × Part 𝔸 W Fml)) (J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)) (sd : Finset 𝔸)
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A'))
    (τ : A → A') : Prop :=
  ∀ (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸) (F : E.Q → Prop) (D₂ : Finset 𝔸)
    (σ₂ : Cfg 𝔸 S W Fml (Y ⊕ A')) (x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)),
    BkAfterCont M sem J₀ J' sd c c' τ E G F D₂ σ₂ x₁ →
    ∀ v, (sys M sem (Env.lazyOf M sem E G (RsOf G (Machine.namesPost J₀) c τ) F)).Reach
      (D₂, σ₂, Sum.inl x₁) v → v.2.1.out = FMap.empty

def BackSafeOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (J₀ : Set (A × Part 𝔸 W Fml)) (J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)) (sd : Finset 𝔸)
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A'))
    (τ : A → A') : Prop :=
  ∀ (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸) (F : E.Q → Prop) (D₂ : Finset 𝔸)
    (σ₂ : Cfg 𝔸 S W Fml (Y ⊕ A')) (x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)),
    BkAfterCont M sem J₀ J' sd c c' τ E G F D₂ σ₂ x₁ →
    ∀ v, (sys M sem (Env.lazyOf M sem E G (RsOf G (Machine.namesPost J₀) c τ) F)).Reach
      (D₂, σ₂, Sum.inl x₁) v → SafeActs M v.2.1

end

end SSA.V76b54c82.SC.Pool
