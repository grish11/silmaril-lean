module

public import Silmaril.SSA.LocalDivergence.Outcomes.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Structural
import Silmaril.Proofs.SSA.LocalDivergence.Choices

/-! Branching of Neel Krishnaswami's concurrent pool at a machine instruction. -/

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

variable {B' N' : Finset A} {σ'' : Cfg A S W F X}

/-- For a scheduled return, fork, stop, join, detach or lock node,
any two fresh steps agree on the allocation, learned names and entire
successor up to a permutation fixing all known names. -/
theorem structural_orbit (hm : M.Equivariant)
    (hs : ∀ (π : FinPerm A) φ p, p ∈ sem φ → π • p ∈ sem (π • φ))
    (hg : σ.toTbl.Good sem) (hk : Supports (↑D : Set A) σ) (hf : supp g ⊆ D) (ht : t ∈ D)
    (hn : ∀ k v κ p, σ.pool.val t ≠ some (Tree.node ⟨.inl k, v⟩ κ, p))
    (h : Step M sem σ g t B N σ') (k : Step M sem σ g t B' N' σ'')
    (hd : Disjoint B D) (kd : Disjoint B' D) :
    ∃ π : FinPerm A, (∀ x ∈ D, π x = x) ∧ B.map π.toEmbedding = B' ∧
      N.map π.toEmbedding = N' ∧ π • σ' = σ'' :=
  Proofs.structural_orbit hm hs hg hk hf ht hn h k hd kd

/-- Finiteness at the active unframed instructions suffices to cover all
successors of this pool up to fresh renaming. -/
theorem choices_at (hw : NomSepAlg.W1 A W) (hp : ∀ a, M.PersAct a)
    (hm : M.Equivariant) (hs : ∀ (π : FinPerm A) φ p, p ∈ sem φ → π • p ∈ sem (π • φ))
    (hg : Good M sem D σ g) (hk : Supports (↑D : Set A) σ) (hf : supp g ⊆ D)
    (hc : FiniteChoices M σ) :
    ∃ s : Finset (Finset A × Cfg A S W F X), ∀ t B N σ', Step M sem σ g t B N σ' →
      Disjoint B D → ∃ π : FinPerm A, (∀ x ∈ D, π x = x) ∧
        ((D ∪ N).map π.toEmbedding, π • σ') ∈ s :=
  Proofs.choices_at hw hp hm hs hg hk hf hc

/-- Finiteness of the nominal outcome sets of the machine implies the
branching hypothesis for divergence transfer, for every pool result type. -/
theorem finiteBranching (hw : NomSepAlg.W1 A W) (hp : ∀ a, M.PersAct a)
    (hm : M.Equivariant) (hs : ∀ (π : FinPerm A) φ p, p ∈ sem φ → π • p ∈ sem (π • φ))
    (hf : ∀ a w O, M.step a w = some O → O.Finite) : FiniteBranching M sem X :=
  Proofs.finiteBranching hw hp hm hs hf

end SSA.LocalDivergence
