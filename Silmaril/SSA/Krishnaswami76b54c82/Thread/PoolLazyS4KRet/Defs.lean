module

public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBack.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KRet
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]

def RetStepOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (X : Type u) [Nominal 𝔸 X] :
    Prop :=
  NomSepAlg.W1 𝔸 W →
  ∀ (E₀ : SSA.Pool.Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E₀.Q] (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml X)
    (q : E₀.Q) (t : 𝔸) (x : X) (p : Part 𝔸 W Fml) (r' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E₀.Q),
    Known E₀ D σ q → Fits sem σ (E₀.part q) → σ.pool.val t = some (Tree.ret x, p) →
    (sys M sem E₀).step (D, (σ.dropThr t).putOut t x p, q) r' →
    ∃ v' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E₀.Q,
      (sys M sem E₀).step (D, σ, q) v' ∧ v'.2.1.pool.val t = some (Tree.ret x, p) ∧
      r' = (v'.1, (v'.2.1.dropThr t).putOut t x p, v'.2.2) ∧ (sys M sem E₀).step v' r'

def RetMoveOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (X : Type u) [Nominal 𝔸 X] :
    Prop :=
  NomSepAlg.W1 𝔸 W →
  ∀ (E₀ : SSA.Pool.Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E₀.Q] (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml X)
    (q : E₀.Q) (t : 𝔸) (x : X) (p : Part 𝔸 W Fml) (acc : Bool)
    (r' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E₀.Q),
    Known E₀ D σ q → Fits sem σ (E₀.part q) → σ.pool.val t = some (Tree.ret x, p) →
    (sys M sem E₀).move (D, (σ.dropThr t).putOut t x p, q) acc r' →
    r'.2.1.out.val t = some (x, p) →
    ∃ v' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E₀.Q,
      (sys M sem E₀).move (D, σ, q) acc v' ∧ v'.2.1.pool.val t = some (Tree.ret x, p) ∧
      r' = (v'.1, (v'.2.1.dropThr t).putOut t x p, v'.2.2) ∧ (sys M sem E₀).step v' r'

def MergeStepOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (Y Z : Type u)
    [Nominal 𝔸 Y] [Nominal 𝔸 Z] : Prop :=
  NomSepAlg.W1 𝔸 W →
  ∀ (E₀ : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E₀.Q] (d : Z → Tree (thrSigF 𝔸 Fml S).R Y)
    (F₀ : E₀.Q → Prop) (u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E₀.Q)
    (v r' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E₀.Q))
    (D : Finset 𝔸),
    FRelOf sem E₀ (Sound M sem E₀) d u v → Known E₀ u.1 u.2.1 u.2.2 → v.1 ⊆ D →
    (sys M sem (E₀.resume M sem d F₀)).step (D, v.2.1, v.2.2) r' → r'.2.1.out = FMap.empty →
    ∃ (u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E₀.Q)
      (v' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E₀.Q)),
      (sys M sem E₀).step u u' ∧ (sys M sem (E₀.resume M sem d F₀)).step v v' ∧
      FRelOf sem E₀ (Sound M sem E₀) d u' v' ∧ v'.1 ⊆ r'.1 ∧ v'.2 = r'.2

def MergeMoveOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (Y Z : Type u)
    [Nominal 𝔸 Y] [Nominal 𝔸 Z] : Prop :=
  NomSepAlg.W1 𝔸 W → (∀ a, M.PersAct a) → (∀ a, M.LocalAct a) → M.NoInvent → M.Equivariant →
  ∀ (E₀ : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E₀.Q] (d : Z → Tree (thrSigF 𝔸 Fml S).R Y)
    (F₀ : E₀.Q → Prop) (u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E₀.Q)
    (v r' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E₀.Q))
    (D : Finset 𝔸) (acc : Bool),
    FRelOf sem E₀ (Sound M sem E₀) d u v → Known E₀ u.1 u.2.1 u.2.2 → v.1 ⊆ D →
    (sys M sem (E₀.resume M sem d F₀)).move (D, v.2.1, v.2.2) acc r' →
    ∃ (u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E₀.Q)
      (v' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E₀.Q)),
      (sys M sem E₀).tr u u' ∧ (sys M sem (E₀.resume M sem d F₀)).tr v v' ∧
      FRelOf sem E₀ (Sound M sem E₀) d u' v' ∧ v'.1 ⊆ r'.1 ∧ v'.2 = r'.2

def ContDetOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (Y Z : Type u)
    [Nominal 𝔸 Y] [Nominal 𝔸 Z] : Prop :=
  ∀ (E₀ : SSA.Pool.Env 𝔸 W Fml Y) (d : Z → Tree (thrSigF 𝔸 Fml S).R Y) (F₀ : E₀.Q → Prop) (t : 𝔸)
    (v r₁ r₂ : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E₀.Q))
    (D : Finset 𝔸) (acc₁ acc₂ : Bool),
    v.2.1.out.dom = {t} →
    (sys M sem (E₀.resume M sem d F₀)).move v acc₁ r₁ →
    (sys M sem (E₀.resume M sem d F₀)).move (D, v.2.1, v.2.2) acc₂ r₂ →
    r₁.2.1.out = FMap.empty → r₂.2.1.out = FMap.empty → r₁.2 = r₂.2

end

end SSA.V76b54c82.SC.Pool
