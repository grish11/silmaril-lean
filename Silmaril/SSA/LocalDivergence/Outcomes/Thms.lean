module

public import Silmaril.SSA.LocalDivergence.Orbits.Thms
import Silmaril.Proofs.SSA.LocalDivergence.Structural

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

end SSA.LocalDivergence
