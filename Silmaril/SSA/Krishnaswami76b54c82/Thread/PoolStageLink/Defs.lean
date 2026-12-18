module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyBack.Defs
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyPreStart.Defs
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStage.Defs
public import Silmaril.SSA.KrishnaswamiUnifForward.Thread.PoolLazyPreKeep.Defs

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolStageLink
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt tk)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt LzSt.start bdPerm)
open _root_.SSA.V35c1ddb8.SC.Pool (PrAt)
open _root_.SSA.V6807f849.SC.Pool (LibOk)
open _root_.SSA.Vc314fd3e.SC.Pool (PreOut)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf LzThr)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

def JrOf (G : Finset 𝔸) (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)) (z : Y ⊕ A)
    (p : Part 𝔸 W Fml) : Prop :=
  ∃ D : Finset 𝔸, G ⊆ D ∧ (z, p) ∈ sumPost (Set.univ : Set (Y × Part 𝔸 W Fml)) (J D)

def RsOf (G : Finset 𝔸) (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml))
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (τ : A → A') (z' : Y ⊕ A') (p : Part 𝔸 W Fml)
    (u : Tree (thrSigF 𝔸 Fml S).R Y) : Prop :=
  ∃ (z : Y ⊕ A) (π : FinPerm 𝔸), JrOf G J z p ∧ Sum.map id τ z = z' ∧
    (∀ a ∈ G ∪ supp (𝔸 := 𝔸) z' ∪ supp (𝔸 := 𝔸) p, π a = a) ∧ u = π • Tree.go c z

abbrev lazyGate (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸) (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml))
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (τ : A → A') : SSA.Pool.Env 𝔸 W Fml (Y ⊕ A') :=
  (Env.lazyOf M sem E G (RsOf G J c τ) fun _ => False).gate fun _ => False

def StageFwdInfOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (J₀ : Set (A × Part 𝔸 W Fml)) (J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)) (sd : Finset 𝔸)
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A'))
    (τ : A → A') : Prop :=
  UnifHypR M sem (Machine.namesPost J₀) J' sd c c' τ →
  (∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ a p, (a, p) ∈ J₀ → (π • a, π • p) ∈ J₀) →
  (∀ D a p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) →
    (a, p) ∈ Machine.namesPost J₀ D →
    LeRet M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p) →
  ∀ (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸), E.Named G → sd ⊆ G →
    (∀ (q : E.Q) (B N : Finset 𝔸) (l : MvLbl 𝔸 W Fml Y) (acc : Bool) (q' : E.Q),
      E.move q B N l acc q' → N = B) →
    ∀ (D : Finset 𝔸) (T : Tbl 𝔸 W Fml) (t : 𝔸) (a : A) (p : Part 𝔸 W Fml) (ot : Option Fml)
      (o : LibSt 𝔸 S W Fml Y E.Q),
      LFirst M sem E (fun _ => False) G D T t p ot o →
      (a, p) ∈ Machine.namesPost J₀ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) →
      (∃ s₀ : Finset 𝔸,
        Supports (↑s₀ : Set 𝔸)
          (Cfg.one T t (Tree.ret (τ a) : Tree (thrSigF 𝔸 Fml S).R A') p ot) ∧
        Disjoint s₀ o.free) →
      ((sys M sem (Env.liberal M sem E fun _ => False)).into fun u => t ∈ u.2.1.pool.dom).Inf
        (D, Cfg.one T t (Tree.dagger c a) p ot, o) →
      ∃ n : ℕ, (sys M sem (lazyGate M sem E G (Machine.namesPost J₀) c τ)).Inf
        (D, Cfg.one T t (Tree.rounds c' n (τ a)) p ot,
          (Sum.inl (LzSt.start S Y ((Env.liberal M sem E fun _ => False).part o) o D), false))

def StageBackInfOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (J₀ : Set (A × Part 𝔸 W Fml)) (J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)) (sd : Finset 𝔸)
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A'))
    (τ : A → A') : Prop :=
  UnifHypR M sem (Machine.namesPost J₀) J' sd c c' τ →
  (∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ a p, (a, p) ∈ J₀ → (π • a, π • p) ∈ J₀) →
  (∀ D a p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) →
    (a, p) ∈ Machine.namesPost J₀ D →
    LeRet M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p) →
  ∀ (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸), E.Named G → sd ⊆ G →
    (∀ (q : E.Q) (B N : Finset 𝔸) (l : MvLbl 𝔸 W Fml Y) (acc : Bool) (q' : E.Q),
      E.move q B N l acc q' → N = B) →
    ∀ (s : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q) (D : Finset 𝔸) (T : Tbl 𝔸 W Fml) (t : 𝔸) (a : A)
      (p : Part 𝔸 W Fml) (ot : Option Fml) (o : LibSt 𝔸 S W Fml Y E.Q) (n : ℕ),
      LBdry M sem E (fun _ => False) G (Machine.namesPost J₀) c' τ s D T t a p ot o →
      (sys M sem (lazyGate M sem E G (Machine.namesPost J₀) c τ)).Inf
        (D, Cfg.one T t (Tree.rounds c' n (τ a)) p ot,
          (Sum.inl (LzSt.start S Y ((Env.liberal M sem E fun _ => False).part o) o D), false)) →
      (sys M sem E).Inf s ∨
        ∃ (s₁ s₂ s₃ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q) (D₂ : Finset 𝔸) (T₂ : Tbl 𝔸 W Fml)
          (t₂ : 𝔸) (a₂ : A) (p₂ : Part 𝔸 W Fml) (ot₂ : Option Fml)
          (o₂ : LibSt 𝔸 S W Fml Y E.Q),
          (sys M sem E).Reach s s₁ ∧ (sys M sem E).move s₁ true s₂ ∧
          (sys M sem E).Reach s₂ s₃ ∧
          LBdry M sem E (fun _ => False) G (Machine.namesPost J₀) c' τ s₃ D₂ T₂ t₂ a₂ p₂ ot₂
            o₂ ∧
          (sys M sem (Env.liberal M sem E fun _ => False)).Inf
            (D₂, Cfg.one T₂ t₂ (Tree.dagger c a₂) p₂ ot₂, o₂)

def LinkOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (J₀ : Set (A × Part 𝔸 W Fml)) (J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)) (sd : Finset 𝔸)
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A'))
    (τ : A → A') : Prop :=
  UnifHypR M sem (Machine.namesPost J₀) J' sd c c' τ →
  (∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ a p, (a, p) ∈ J₀ → (π • a, π • p) ∈ J₀) →
  ∀ (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸)
    (G : Finset 𝔸) (F : E.Q → Prop),
    BackHyp M sem E own G → sd ⊆ G →
    (∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q)) →
    ∀ (D : Finset 𝔸) (σ σ' : Cfg 𝔸 S W Fml (Y ⊕ A')) (g z₀ : Part 𝔸 W Fml)
      (o : LibSt 𝔸 S W Fml Y E.Q) (sn B : Finset 𝔸) (s : 𝔸) (z : Y ⊕ A') (r : Part 𝔸 W Fml)
      (tk : Option Fml) (x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) (bs : List (𝔸 × 𝔸))
      (x' : LibSt 𝔸 S W Fml Y E.Q) (av : Finset 𝔸),
      PreStart M sem E G (RsOf G (Machine.namesPost J₀) c τ) F D σ g o sn →
      PreOut σ o →
      FitsAt sem σ g z₀ →
      LzThr M sem (Env.liberal M sem E F) G (RsOf G (Machine.namesPost J₀) c τ)
        (LzSt.start S Y g o sn) B B (.cont s z r tk) x₁ →
      Move sem σ g (.cont s z r tk) σ' (shown x₁) →
      Fits sem σ' (shown x₁) →
      Disjoint B (D ∪ supp (𝔸 := 𝔸) z₀.1) →
      Known (Env.lazyOf M sem E G (RsOf G (Machine.namesPost J₀) c τ) F)
        (D ∪ B ∪ supp (𝔸 := 𝔸) z₀.1) σ' (Sum.inl x₁) →
      σ'.out = FMap.empty →
      PrAt bs x₁ →
      LzBackT M sem E F (Tree.go c') bs ⟨∅⟩ (D ∪ B ∪ supp (𝔸 := 𝔸) z₀.1) σ' (shown x₁) x₁
        (D ∪ B ∪ supp (𝔸 := 𝔸) z₀.1 ∪ (bs.map Prod.snd).toFinset)
        ((bdPerm bs • x₁.pool).withTbl σ'.toTbl) x' →
      Known (Env.liberal M sem E F) (D ∪ B ∪ supp (𝔸 := 𝔸) z₀.1 ∪ (bs.map Prod.snd).toFinset)
        ((bdPerm bs • x₁.pool).withTbl σ'.toTbl) x' →
      x'.free = x₁.env.free ∪ ((bs.map Prod.snd).toFinset \ (D ∪ B ∪ supp (𝔸 := 𝔸) z₀.1)) →
      LibOk E G x' →
      ∃ (z₃ : Y ⊕ A) (j : Finset 𝔸),
        Disjoint j (av ∪ (D ∪ B ∪ supp (𝔸 := 𝔸) z₀.1 ∪ (bs.map Prod.snd).toFinset)) ∧
        Sum.map id τ z₃ = z ∧
        (bdPerm bs • x₁.pool).withTbl σ'.toTbl = Cfg.one σ'.toTbl s (Tree.go c z₃) r tk ∧
        LFirst M sem E F G (D ∪ B ∪ supp (𝔸 := 𝔸) z₀.1 ∪ (bs.map Prod.snd).toFinset ∪ j)
          σ'.toTbl s r tk x' ∧
        (z₃, r) ∈ sumPost (Set.univ : Set (Y × Part 𝔸 W Fml))
          (Machine.namesPost J₀
            (D ∪ B ∪ supp (𝔸 := 𝔸) z₀.1 ∪ (bs.map Prod.snd).toFinset ∪ j)) ∧
        Supports (↑(D ∪ B ∪ supp (𝔸 := 𝔸) z₀.1 ∪ (bs.map Prod.snd).toFinset ∪ j) : Set 𝔸)
          (Tree.ret z₃ : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) ∧
        ∃ s₀ : Finset 𝔸,
          Supports (↑s₀ : Set 𝔸)
            (Cfg.one σ'.toTbl s (Tree.ret z : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) r tk) ∧
          Disjoint s₀ x'.free

end

end SSA.V76b54c82.SC.Pool
