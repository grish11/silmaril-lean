module

public import Silmaril.SSA.LocalDivergence.Critical.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Critical
import Silmaril.Proofs.SSA.LocalDivergence.Escape

/-! Critical choices in Neel Krishnaswami's concurrent pool at a machine instruction. -/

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

variable (H : UnifHyp M sem J J' sd c c' τ) {ρ : Cfg A S W F (X ⊕ Z)}

include H in
/-- A separating feedback boundary leads by stationary steps of the
uncut target in the reached context to a critical choice. -/
theorem critical_of_separation
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set A) (Tree.ret a : Tree (thrSigF A F S).R Y) → (a, p) ∈ J D →
      Le M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    (h : Separation M sem J sd c c' τ E t D σ q a p) :
    ∃ K u v, (sys M sem E).SReach (D, σ.setThr t (Tree.dagger c' (τ a)) p, q) (K, v, q) ∧
      sd ⊆ K ∧ Critical M sem E J' c' t K u v q :=
  Proofs.critical_of_separation H hle h

include H in
/-- One specific live instruction has infinitely many nominal outcomes
at the owned world alone. Even excluding any finite set of outcomes,
fresh steps of this actor admit arbitrarily late divergent cuts. -/
theorem critical_choices (hsd : sd ⊆ D) (h : Critical M sem E J' c' t D ρ σ q) :
    ∃ (s : A) (k : S.Kind) (v : S.Arg k), ∃ κ p, ∃ (O : Set (Res A (S.Ret k × W))),
      ρ.pool.val s = some (Tree.node ⟨.inl k, v⟩ κ, p) ∧
      M.step ⟨k, v⟩ p.1 = some O ∧ O.Infinite ∧
      ∀ (f : Finset (Res A (S.Ret k × W))) n,
        ∃ B N, ∃ (b : S.Ret k) (w : W), Res.mk B (b, w) ∈ O ∧ Res.mk B (b, w) ∉ f ∧
          Disjoint B D ∧ D ∪ N = D ∪ supp (b, w) ∧
          Step M sem ρ (E.part q) s B N (ρ.setThr s (κ b) (w, p.2)) ∧
          LateCut M sem E c' (D ∪ N) (ρ.setThr s (κ b) (w, p.2)) q n :=
  Proofs.critical_choices H hsd h

include H in
/-- The uncut pool itself has an instruction with infinitely many
unframed nominal outcomes at its current owned part. -/
theorem critical_infinite (hsd : sd ⊆ D) (h : Critical M sem E J' c' t D ρ σ q) :
    ¬ FiniteChoices M σ :=
  Proofs.critical_infinite H hsd h

end SSA.LocalDivergence
