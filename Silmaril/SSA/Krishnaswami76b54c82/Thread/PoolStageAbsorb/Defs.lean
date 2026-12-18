module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageLink.Defs
public import Silmaril.SSA.KrishnaswamiDetThruAll.Thread.DetThruSeq.Defs

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolStageAbsorb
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
open _root_.SSA.Vb0560279.SC.Pool (Cfg.idle)
open _root_.SSA.Vc314fd3e.SC.Pool (PreOut)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf LzThr)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)
open _root_.SSA.Ve4af7af9.SC.Pool (LibJoinF)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

def AbsorbOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (J₀ : Set (A × Part 𝔸 W Fml)) (J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)) (sd : Finset 𝔸)
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A'))
    (τ : A → A') : Prop :=
  UnifHypR M sem (Machine.namesPost J₀) J' sd c c' τ →
  ∀ (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸)
    (G : Finset 𝔸) (F : E.Q → Prop),
    BackHyp M sem E own G → sd ⊆ G →
    (∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q)) →
    ∀ (D : Finset 𝔸) (σ σ' : Cfg 𝔸 S W Fml (Y ⊕ A')) (g z₀ : Part 𝔸 W Fml)
      (o : LibSt 𝔸 S W Fml Y E.Q) (sn B : Finset 𝔸) (s : 𝔸) (z : Y ⊕ A') (r : Part 𝔸 W Fml)
      (tk : Option Fml) (x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) (bs : List (𝔸 × 𝔸))
      (x' : LibSt 𝔸 S W Fml Y E.Q) (j : Finset 𝔸)
      (u₁ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
      (s₁ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q) (π₁ : FinPerm 𝔸) (m₁ : Cfg 𝔸 S W Fml Y),
      PreStart M sem E G (RsOf G (Machine.namesPost J₀) c τ) F D σ g o sn →
      PreOut σ o →
      g = (Env.liberal M sem E F).part o →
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
      BRel sem (Env.liberal M sem E F) (Tree.go c')
        (D, σ, ((Cfg.idle : Cfg 𝔸 S W Fml Y), g, o)) u₁ →
      LibJoinF M sem E G π₁ u₁ s₁ m₁ →
      ∃ (π₃ : FinPerm 𝔸) (m₃ : Cfg 𝔸 S W Fml Y),
        LibJoinF M sem E G π₃
          (D ∪ B ∪ supp (𝔸 := 𝔸) z₀.1 ∪ (bs.map Prod.snd).toFinset ∪ j,
            Cfg.one σ'.toTbl s (Tree.go c' z) r tk, x') s₁ m₃

end

end SSA.V76b54c82.SC.Pool
