module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageFut.Defs
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageFwd.Defs

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolStageDiv
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt.start)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

def StageLeftOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)) (J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml))
    (sd : Finset 𝔸)
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A'))
    (τ : A → A') : Prop :=
  UnifHypR M sem J J' sd c c' τ →
  (∀ D a p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
    LeRet M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p) →
  ∀ (D D₁ : Finset 𝔸) (a : A) (p : Part 𝔸 W Fml), sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
    ∀ (E₀ : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E₀.Q] (T : Tbl 𝔸 W Fml) (t : 𝔸)
      (o : Option Fml) (q : E₀.Q), D ⊆ D₁ → Start E₀ D₁ T t p o q →
      Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E₀.part q) →
      ∀ FQ BQ : E₀.Q → Prop,
        (Sys.Fut (sys M sem E₀)) (fun w => FQ w.2.2) (fun w => BQ w.2.2)
          (D₁, Cfg.one T t (Tree.dagger c a) p o, q) →
        (Sys.Fut (sys M sem E₀)) (fun w => FQ w.2.2) (fun w => BQ w.2.2)
            (D₁, Cfg.one T t (Tree.dagger c' (τ a)) p o, q) ∨
          (Sys.Fut ((sys M sem E₀).into fun u => t ∈ u.2.1.pool.dom)) (fun w => FQ w.2.2)
            (fun w => BQ w.2.2) (D₁, Cfg.one T t (Tree.dagger c a) p o, q)

def StageFwdOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (J₀ : Set (A × Part 𝔸 W Fml)) (J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)) (sd : Finset 𝔸)
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A'))
    (τ : A → A') : Prop :=
  UnifHypR M sem (Machine.namesPost J₀) J' sd c c' τ →
  (∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ a p, (a, p) ∈ J₀ → (π • a, π • p) ∈ J₀) →
  (∀ D a p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) →
    (a, p) ∈ Machine.namesPost J₀ D →
    LeRet M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p) →
  ∀ (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸) (F : E.Q → Prop),
    E.Named G → sd ⊆ G →
    (∀ (q : E.Q) (B N : Finset 𝔸) (l : MvLbl 𝔸 W Fml Y) (acc : Bool) (q' : E.Q),
      E.move q B N l acc q' → N = B) →
    (∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q)) →
    (∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q') →
    ∀ (D : Finset 𝔸) (T : Tbl 𝔸 W Fml) (t : 𝔸) (a : A) (p : Part 𝔸 W Fml) (ot : Option Fml)
      (o : LibSt 𝔸 S W Fml Y E.Q),
      LFirst M sem E F G D T t p ot o →
      (a, p) ∈ Machine.namesPost J₀ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) →
      (∃ s₀ : Finset 𝔸,
        Supports (↑s₀ : Set 𝔸)
          (Cfg.one T t (Tree.ret (τ a) : Tree (thrSigF 𝔸 Fml S).R A') p ot) ∧
        Disjoint s₀ o.free) →
      (Sys.Fut ((sys M sem (Env.liberal M sem E F)).into fun u => t ∈ u.2.1.pool.dom)) (libFQ F) libBQ
        (D, Cfg.one T t (Tree.dagger c a) p ot, o) →
      ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
        (Sys.Fut (sys M sem (lazyGateF M sem E G F (Machine.namesPost J₀) c τ))) (lzFQ F) lzBQ
          (D, Cfg.one T t (Tree.rounds c' n (τ a)) p ot,
            (Sum.inl (LzSt.start S Y ((Env.liberal M sem E F).part o) o D), false))

def StageBackDivOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (J₀ : Set (A × Part 𝔸 W Fml)) (J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)) (sd : Finset 𝔸)
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A'))
    (τ : A → A') : Prop :=
  UnifHypR M sem (Machine.namesPost J₀) J' sd c c' τ →
  (∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ a p, (a, p) ∈ J₀ → (π • a, π • p) ∈ J₀) →
  (∀ D a p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) →
    (a, p) ∈ Machine.namesPost J₀ D →
    LeRet M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p) →
  ∀ (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸) (F : E.Q → Prop),
    E.Named G → sd ⊆ G →
    (∀ (q : E.Q) (B N : Finset 𝔸) (l : MvLbl 𝔸 W Fml Y) (acc : Bool) (q' : E.Q),
      E.move q B N l acc q' → N = B) →
    (∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q)) →
    (∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q') →
    (∀ q B N l q', ¬ E.move q B N l true q') →
    ∀ (s : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q) (D : Finset 𝔸) (T : Tbl 𝔸 W Fml) (t : 𝔸) (a : A)
      (p : Part 𝔸 W Fml) (ot : Option Fml) (o : LibSt 𝔸 S W Fml Y E.Q) (n : ℕ),
      LBdry M sem E F G (Machine.namesPost J₀) c' τ s D T t a p ot o →
      (Sys.Fut (sys M sem (lazyGateF M sem E G F (Machine.namesPost J₀) c τ))) (lzFQ F) lzBQ
        (D, Cfg.one T t (Tree.rounds c' n (τ a)) p ot,
          (Sum.inl (LzSt.start S Y ((Env.liberal M sem E F).part o) o D), false)) →
      DivF M sem E F s ∨
        ∃ (s₃ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q) (D₂ : Finset 𝔸) (T₂ : Tbl 𝔸 W Fml)
          (t₂ : 𝔸) (a₂ : A) (p₂ : Part 𝔸 W Fml) (ot₂ : Option Fml)
          (o₂ : LibSt 𝔸 S W Fml Y E.Q),
          (sys M sem E).Reach s s₃ ∧ F s₃.2.2 ∧
          LBdry M sem E F G (Machine.namesPost J₀) c' τ s₃ D₂ T₂ t₂ a₂ p₂ ot₂ o₂ ∧
          LibFut M sem E F (D₂, Cfg.one T₂ t₂ (Tree.dagger c a₂) p₂ ot₂, o₂) ∧
          ((∀ b', Tree.rounds c' n (τ a) ≠ Tree.ret (Sum.inr b')) →
            ∃ s₁ s₂ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q,
              (sys M sem E).Reach s s₁ ∧ (sys M sem E).step s₁ s₂ ∧ (sys M sem E).Reach s₂ s₃)

def StageSplitFutOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (J₀ : Set (A × Part 𝔸 W Fml)) (J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)) (sd : Finset 𝔸)
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A'))
    (τ : A → A') : Prop :=
  UnifHypR M sem (Machine.namesPost J₀) J' sd c c' τ →
  ∀ (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸) (F : E.Q → Prop),
    E.Named G → sd ⊆ G →
    (∀ (q : E.Q) (B N : Finset 𝔸) (l : MvLbl 𝔸 W Fml Y) (acc : Bool) (q' : E.Q),
      E.move q B N l acc q' → N = B) →
    (∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q)) →
    (∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q') →
    ∀ (D : Finset 𝔸) (T : Tbl 𝔸 W Fml) (t : 𝔸) (a : A) (p : Part 𝔸 W Fml) (ot : Option Fml)
      (o : LibSt 𝔸 S W Fml Y E.Q),
      LFirst M sem E F G D T t p ot o →
      (a, p) ∈ Machine.namesPost J₀ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) →
      (Sys.Fut ((sys M sem (Env.liberal M sem E F)).into fun u => t ∈ u.2.1.pool.dom)) (libFQ F) libBQ
        (D, Cfg.one T t (Tree.dagger c a) p ot, o) →
      ∃ n₀ : ℕ, ∀ m, n₀ ≤ m →
        (Sys.Fut ((sys M sem ((Env.goOn M sem E F (Tree.go c)).gate fun x => F x.2.2.env)).into
            (StaysG t))) (goFQ F) goBQ
          (D, Cfg.one T t (Tree.rounds c (m + 1) a) p ot,
            ((idleRest, (Env.liberal M sem E F).part o, o), false))

end

end SSA.V76b54c82.SC.Pool
