module

public import Silmaril.SSA.LocalDivergence.Outcomes.Thms

/-! The choices required to separate iterations in Neel Krishnaswami's pool calculus. -/

@[expose] public section
namespace SSA.LocalDivergence
universe u
open Nom Pool
open scoped ProdAlg
variable {A W F X Z : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [Nominal A X] [Nominal A Z]
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]

/-- There is stationary divergence when the pending continuations
are given finite feedback budgets of at least `n` and then cut at bottom. -/
def LateCut (M : Machine A S W) (sem : F → Set (Part A W F)) (E : Env A W F X)
    (c' : Z → Tree (thrSigF A F S).R (X ⊕ Z)) (D : Finset A) (ρ : Cfg A S W F (X ⊕ Z))
    (q : E.Q) (n : ℕ) : Prop :=
  ∃ v, PRel (CutGE c' (fun _ => ⊥) n) InlRel ρ v ∧ (sys M sem E).Div (D, v, q)

/-- A good pool before binding and its nondivergent uncut version.
All roots are exposed. Arbitrarily large cuts diverge, but **each**
possible fresh successor loses that property. -/
structure Critical (M : Machine A S W) (sem : F → Set (Part A W F)) (E : Env A W F X)
    [MulAction (FinPerm A) E.Q] (J' : Finset A → Set (Z × Part A W F))
    (c' : Z → Tree (thrSigF A F S).R (X ⊕ Z)) (t : A)
    (D : Finset A) (ρ : Cfg A S W F (X ⊕ Z)) (σ : Cfg A S W F X) (q : E.Q) : Prop where
  known : Known E D σ q
  good : GoodQ M sem (syncPost t J') D ρ (E.part q)
  supported : Supports (↑D : Set A) ρ
  bound : PRel (Bnd (Tree.dagger c')) InlRel ρ σ
  exposed : ∀ s z p, ρ.pool.val s ≠ some (Tree.ret (Sum.inr z), p)
  fails : ¬ (sys M sem E).Div (D, σ, q)
  cuts : ∀ n, LateCut M sem E c' D ρ q n
  bounded : ∀ s B N v, Step M sem ρ (E.part q) s B N v → Disjoint B D →
    ∃ n, ¬ LateCut M sem E c' (D ∪ N) v q n

end SSA.LocalDivergence
