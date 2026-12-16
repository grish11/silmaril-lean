module

public import Silmaril.SSA.LocalDivergence.Stationary.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Prepare
import Silmaril.Proofs.SSA.LocalDivergence.Switch

/-! Divergence at feedback boundaries of Neel Krishnaswami’s pools. -/

public section
namespace SSA.LocalDivergence
universe u
open Nom Pool SepAlg
open scoped ProdAlg
variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [Nominal A X]
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D B N : Finset A} {σ σ' : Cfg A S W F X} {g g' : Part A W F} {t : A}
variable {E : Env A W F X} [MulAction (FinPerm A) E.Q] {q q' : E.Q} {p : Part A W F}
  {Y Z : Type u} [Nominal A Y] [Nominal A Z]
  {J : Finset A → Set (Y × Part A W F)} {J' : Finset A → Set (Z × Part A W F)}
  {sd : Finset A} {c : Y → Tree (thrSigF A F S).R (X ⊕ Y)}
  {c' : Z → Tree (thrSigF A F S).R (X ⊕ Z)} {τ : Y → Z} {a : Y}

variable {l r : Y → Tree (thrSigF A F S).R X} {ρ : Cfg A S W F (X ⊕ Y)}

/-- The scheduled thread can step synchronously even while another
thread awaits feedback. The actor and exact fresh and learned names agree. -/
theorem sync_actor (hj : ∀ D₁ D₂, D₁ ⊆ D₂ → J D₁ ⊆ J D₂)
    (h : Sync M sem l r t J D ρ σ σ' g) {s : A} {v : Cfg A S W F X}
    (hs : ∀ z p, ρ.pool.val s ≠ some (Tree.ret (Sum.inr z), p))
    (ht : Step M sem σ g s B N v) (hd : Disjoint B D) :
    ∃ ρ' v', Step M sem σ' g s B N v' ∧ Sync M sem l r t J (D ∪ N) ρ' v v' g :=
  Proofs.sync_actor hj h hs ht hd

end SSA.LocalDivergence
