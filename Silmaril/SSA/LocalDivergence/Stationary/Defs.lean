module

public import Silmaril.SSA.LocalDivergence.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong4.Thms

/-! Feedback boundaries in Neel Krishnaswami's resource-carrying pool.
The obstruction below compares the *same* table, parts and other threads. -/

@[expose] public section
namespace SSA.LocalDivergence
universe u
open Nom Pool SepAlg
open scoped ProdAlg
variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [Nominal A X]
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {Y Z : Type u} [Nominal A Y] [Nominal A Z]

/-- A single live feedback boundary after the last environment move.
Both configurations use the same frame. The only change is the
continuation tree of thread `t`. -/
structure Separation (M : Machine A S W) (sem : F → Set (Part A W F))
    (J : Finset A → Set (Y × Part A W F)) (sd : Finset A)
    (c : Y → Tree (thrSigF A F S).R (X ⊕ Y))
    (c' : Z → Tree (thrSigF A F S).R (X ⊕ Z)) (τ : Y → Z)
    (E : Env A W F X) [MulAction (FinPerm A) E.Q] (t : A) (D : Finset A)
    (σ : Cfg A S W F X) (q : E.Q) (a : Y) (p : Part A W F) : Prop where
  params : sd ⊆ D
  entry : Supports (↑D : Set A) (Tree.ret a : Tree (thrSigF A F S).R Y)
  inv : (a, p) ∈ J D
  thread : σ.pool.val t = some (Tree.dagger c a, p)
  known : Known E D σ q
  good : Good M sem D σ (E.part q)
  diverges : (sys M sem E).Div (D, σ, q)
  fails : ¬ DivAt M sem E D (σ.setThr t (Tree.dagger c' (τ a)) p) q q

end SSA.LocalDivergence
