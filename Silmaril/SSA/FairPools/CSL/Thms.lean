module

public import Silmaril.SSA.FairPools.CSL.Defs
import Silmaril.Proofs.SSA.FairPools.CSL.Soundness

/-!
# Wait rules for Neel Krishnaswami's resource-annotated pools

New results for *ssa-v2*, fork plan §§4.2, 7 (stage 9).
See `docs/projects/ssa-fair-pools.md` for the extent of the rules.
-/

public section
universe u
namespace SSA.FairPools.CSL
open Nom Pool SepAlg
open scoped Pointwise ProdAlg
variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W F X : Type u}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)]
  [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {G : Cfg A S W F X → Prop}
  {g p : Part A W F} {σ τ : Cfg A S W F X} {D B N : Finset A}
  {t s ℓ : A} {c : Tree (thrSigF A F S).R X} {n k : ℕ}
  {e : Execution M sem g X}

theorem Execution.good (e : Execution M sem g X) (k : ℕ) : Good M sem (e.known k) (e.pool k) g :=
  Proofs.good e k

/-- An obligation cannot be left with a returned, stopped or bottom thread. -/
theorem Duty.live (h : Duty M sem G n t c p) : ∃ a κ, c = Tree.node a κ ∧ a.kind ≠ .inr .stop :=
  Proofs.live h

/-- A good finite execution cannot be maximal with an undischarged obligation. -/
theorem Owed.ready (hg : Good M sem D σ g) (h : Owed M sem G σ) (hn : ¬ G σ) :
    ∃ t, Ready M sem g D σ t :=
  Proofs.owed_ready hg h hn

theorem Owed.step (hg : Good M sem D σ g) (h : Owed M sem G σ) (hn : ¬ G σ)
    (hs : Step M sem σ g s B N τ) (hf : Disjoint B D) : G τ ∨ Owed M sem G τ :=
  Proofs.owed_step hg h hn hs hf

/-- Interference from other threads preserves the owner's tree and part.
A weakly fair execution must observe the goal. -/
theorem Owed.eventual (hf : e.fair .weak) (h : Owed M sem G (e.pool k)) :
    ∃ j, k ≤ j ∧ G (e.pool j) :=
  Proofs.eventual hf h

end SSA.FairPools.CSL
