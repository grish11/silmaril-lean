module

public import Silmaril.SSA.LocalDivergence.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Frame

/-! # Divergence of Neel Krishnaswami's pools with local actions -/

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

/-- A compatible replacement frame preserves the thread, fresh set,
updated known names and entire successor pool of each step. -/
theorem step (hw : NomSepAlg.W1 A W) (hl : ∀ a, M.LocalAct a)
    (hs : Good M sem D σ g) (hσ : Supports (↑D : Set A) σ)
    (hg : supp g ⊆ D) (hg' : supp g' ⊆ D) (hf : Fits sem σ g')
    (h : Step M sem σ g t B N σ') (hd : Disjoint B D) :
    ∃ N', Step M sem σ g' t B N' σ' ∧ D ∪ N' = D ∪ N :=
  Proofs.step hw hl hs hσ hg hg' hf h hd

end SSA.LocalDivergence
