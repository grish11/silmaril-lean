module

public import Silmaril.SSA.LocalDivergence.Stationary.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Switch
import Silmaril.Proofs.SSA.LocalDivergence.Boundary
import Silmaril.Proofs.SSA.LocalDivergence.Cuts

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

variable (H : UnifHyp M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set A) (Tree.ret a : Tree (thrSigF A F S).R Y) → (a, p) ∈ J D →
      Le M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)

include H hle in
/-- Any failed forward comparison has a single reachable separation at
the requested environment state. The source diverges without another move.
All earlier children, resources and the shared table stay fixed when testing
the target loop at that very entry. -/
theorem reachable_separation {T : Tbl A W F} {o : Option F} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set A) (Tree.ret a : Tree (thrSigF A F S).R Y)) (hj : (a, p) ∈ J D)
    (hs : Start E D T t p o q) (hf : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q))
    (hd : DivAt M sem E D (Cfg.one T t (Tree.dagger c a) p o) q q')
    (hn : ¬ DivAt M sem E D (Cfg.one T t (Tree.dagger c' (τ a)) p o) q q') :
    ∃ K σ b r, (sys M sem E).Reach (D, Cfg.one T t (Tree.dagger c a) p o, q) (K, σ, q') ∧
      Separation M sem J sd c c' τ E t K σ q' b r :=
  Proofs.reachable_separation H hle hsd ha hj hs hf hd hn

include H hle in
/-- Forward projected round order implies full pool order of the two
finite loops with bottom continuations. -/
theorem cut_order (n : ℕ) (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set A) (Tree.ret a : Tree (thrSigF A F S).R Y)) (hj : (a, p) ∈ J D) :
    Le M sem D (Tree.cutOff c (fun _ => ⊥) n a) (Tree.cutOff c' (fun _ => ⊥) n (τ a)) p :=
  Proofs.cut_order H hle n hsd ha hj

include H hle in
/-- In one *fixed* good context, all target approximations diverge
without environment moves. This includes actual divergence before the
cut and divergence at the artificial bottom of the cut. -/
theorem stationary_cuts (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set A) (Tree.ret a : Tree (thrSigF A F S).R Y)) (hj : (a, p) ∈ J D)
    (ht : σ.pool.val t = some (Tree.dagger c a, p))
    (hk : Known E D σ q) (hg : Good M sem D σ (E.part q)) (hd : (sys M sem E).Div (D, σ, q))
    (n : ℕ) :
    (sys M sem E).Div (D, σ.setThr t (Tree.cutOff c' (fun _ => ⊥) n (τ a)) p, q) :=
  Proofs.stationary_cuts H hle hsd ha hj ht hk hg hd n

include H hle in
/-- A necessary obstruction under all-actions locality. With one and
the same set of known names and residual pool, every target bottom cut
diverges autonomously, but its uncut limit does not. -/
theorem autonomous_cuts (hl : ∀ x, M.LocalAct x) (h : Separation M sem J sd c c' τ E t D σ q a p) :
    (autonomous M sem).Div (D, σ) ∧
    (∀ n, (autonomous M sem).Div (D, σ.setThr t (Tree.cutOff c' (fun _ => ⊥) n (τ a)) p)) ∧
    ¬ (autonomous M sem).Div (D, σ.setThr t (Tree.dagger c' (τ a)) p) :=
  Proofs.autonomous_cuts H hle hl h

end SSA.LocalDivergence
