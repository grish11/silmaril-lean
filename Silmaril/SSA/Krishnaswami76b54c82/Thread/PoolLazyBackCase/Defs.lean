module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyBack.Defs

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyBackCase
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt)
open _root_.SSA.V292a0645.SC.Pool (HeapOk)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt SafeActs lzOf)
open _root_.SSA.V35c1ddb8.SC.Pool (PrAt)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.Ve2a996fe.SC.Pool (BackInv BackInvAt Env.lazyOf ShownAt)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

variable {M : Machine 𝔸 S W}

def BackStepAt (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (dz : Z → Tree (thrSigF 𝔸 Fml S).R Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (bs : List (𝔸 × 𝔸))
    (gh : BkGh 𝔸) (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml Z) (q : (Env.lazyOf M sem E G Rs F).Q)
    (z : Part 𝔸 W Fml) (t : 𝔸) (B N : Finset 𝔸) (σ₁ : Cfg 𝔸 S W Fml Z) : Prop :=
  ∀ (D' : Finset 𝔸) (σ' : Cfg 𝔸 S W Fml Y) (x' : LibSt 𝔸 S W Fml Y E.Q),
    LzBackT M sem E F dz bs gh D σ ((Env.lazyOf M sem E G Rs F).part q) (lzOf q) D' σ' x' →
    BackInvAt M sem E own G Rs F ((D, σ, q), gh) →
    Known (Env.lazyOf M sem E G Rs F) D σ q →
    ShownAt M sem E G Rs F q →
    FitsAt sem σ ((Env.lazyOf M sem E G Rs F).part q) z →
    Step M sem σ ((Env.lazyOf M sem E G Rs F).part q) t B N σ₁ →
    Disjoint B (D ∪ supp z.1) →
    SafeActs M σ → σ.out = FMap.empty → σ₁.out = FMap.empty → PrAt bs (lzOf q) →
    BackInvAt M sem E own G Rs F ((D ∪ N ∪ supp z.1, σ₁, q),
      gh.made ((σ₁.lk.dom ∪ σ₁.th.dom) \ (σ.lk.dom ∪ σ.th.dom))) →
    ∃ (D'' : Finset 𝔸) (σ'' : Cfg 𝔸 S W Fml Y) (x'' : LibSt 𝔸 S W Fml Y E.Q),
      LzBackT M sem E F dz bs (gh.made ((σ₁.lk.dom ∪ σ₁.th.dom) \ (σ.lk.dom ∪ σ.th.dom)))
        (D ∪ N ∪ supp z.1) σ₁ ((Env.lazyOf M sem E G Rs F).part q) (lzOf q) D'' σ'' x'' ∧
      ∀ acc : Bool, (acc = true → F x'.env) →
        (sys M sem (Env.liberal M sem E F)).move (D', σ', x') acc (D'', σ'', x'')

def BackRestAt (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (dz : Z → Tree (thrSigF 𝔸 Fml S).R Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (F : E.Q → Prop) (bs : List (𝔸 × 𝔸))
    (gh : BkGh 𝔸) (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml Z) (g z : Part 𝔸 W Fml)
    (y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) (B N : Finset 𝔸) (l : MvLbl 𝔸 W Fml Z)
    (acc : Bool) (σ₁ : Cfg 𝔸 S W Fml Z) (g₁ : Part 𝔸 W Fml)
    (x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) : Prop :=
  ∀ (D' : Finset 𝔸) (σ' : Cfg 𝔸 S W Fml Y) (x' : LibSt 𝔸 S W Fml Y E.Q),
    LzBackT M sem E F dz bs gh D σ g y D' σ' x' →
    BackInv sem own G gh D σ y ((Env.liberal M sem E F).part y.env) (E.part y.env.env) →
    Supports (↑D : Set 𝔸) σ → Supports (↑D : Set 𝔸) y →
    FitsAt sem σ g z → Disjoint l.names y.wait → Disjoint l.names x₁.wait →
    Move sem σ g l σ₁ g₁ → Fits sem σ₁ g₁ → Disjoint B (D ∪ supp z.1) →
    σ.out = FMap.empty → σ₁.out = FMap.empty → PrAt bs x₁ →
    g.2 = (shown y).2 → g₁.2 = (shown x₁).2 → N ⊆ x₁.seen → HeapOk bs g₁ x₁ →
    BackInv sem own G gh (D ∪ N ∪ supp z.1) σ₁ x₁
      ((Env.liberal M sem E F).part x₁.env) (E.part x₁.env.env) →
    ∃ (D'' : Finset 𝔸) (σ'' : Cfg 𝔸 S W Fml Y) (x'' : LibSt 𝔸 S W Fml Y E.Q),
      LzBackT M sem E F dz bs gh (D ∪ N ∪ supp z.1) σ₁ (shown x₁) x₁ D'' σ'' x'' ∧
      (((sys M sem (Env.liberal M sem E F)).step (D', σ', x') (D'', σ'', x'') ∧
          (acc = true → F y.env.env)) ∨
        (sys M sem (Env.liberal M sem E F)).move (D', σ', x') acc (D'', σ'', x''))

def BackStayAt (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (dz : Z → Tree (thrSigF 𝔸 Fml S).R Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (F : E.Q → Prop) (bs : List (𝔸 × 𝔸))
    (gh : BkGh 𝔸) (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml Z) (g z : Part 𝔸 W Fml)
    (y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) (B N : Finset 𝔸) (l : MvLbl 𝔸 W Fml Z)
    (σ₁ : Cfg 𝔸 S W Fml Z) (g₁ : Part 𝔸 W Fml)
    (x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) : Prop :=
  ∀ (D' : Finset 𝔸) (σ' : Cfg 𝔸 S W Fml Y) (x' : LibSt 𝔸 S W Fml Y E.Q),
    LzBackT M sem E F dz bs gh D σ g y D' σ' x' →
    BackInv sem own G gh D σ y ((Env.liberal M sem E F).part y.env) (E.part y.env.env) →
    Supports (↑D : Set 𝔸) σ → Supports (↑D : Set 𝔸) y →
    FitsAt sem σ g z → Disjoint l.names y.wait → Disjoint l.names x₁.wait →
    Move sem σ g l σ₁ g₁ → Fits sem σ₁ g₁ → Disjoint B (D ∪ supp z.1) →
    σ.out = FMap.empty → σ₁.out = FMap.empty → PrAt bs x₁ →
    g.2 = (shown y).2 → g₁.2 = (shown x₁).2 → N ⊆ x₁.seen → HeapOk bs g₁ x₁ →
    BackInv sem own G gh (D ∪ N ∪ supp z.1) σ₁ x₁
      ((Env.liberal M sem E F).part x₁.env) (E.part x₁.env.env) →
    LzBackT M sem E F dz bs gh (D ∪ N ∪ supp z.1) σ₁ (shown x₁) x₁ D' σ' x'

end

end SSA.V76b54c82.SC.Pool
