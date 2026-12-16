module

public import Silmaril.SSA.LocalDivergence.Outcomes.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Structural
import Silmaril.Proofs.SSA.LocalDivergence.Instruction

/-! Represent a pool turn by a structural successor or an unframed outcome. -/

public section
namespace SSA.LocalDivergence.Proofs
universe u
open Nom Pool SepAlg
open scoped ProdAlg
variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [Nominal A X]
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D B N : Finset A} {σ σ' : Cfg A S W F X} {g g' : Part A W F} {t : A}

private theorem actor_choices (hw : NomSepAlg.W1 A W) (hp : ∀ a, M.PersAct a)
    (hm : M.Equivariant) (hs : ∀ (π : FinPerm A) φ p, p ∈ sem φ → π • p ∈ sem (π • φ))
    (hg : Good M sem D σ g) (hk : Supports (↑D : Set A) σ) (hf : supp g ⊆ D)
    (hc : FiniteChoices M σ) (t : A) :
    ∃ s : Finset (Finset A × Cfg A S W F X), ∀ B N σ', Step M sem σ g t B N σ' →
      Disjoint B D → ∃ π : FinPerm A, (∀ x ∈ D, π x = x) ∧
        ((D ∪ N).map π.toEmbedding, π • σ') ∈ s := by
  classical
  by_cases hb : ∃ k v κ p, σ.pool.val t = some (Tree.node ⟨.inl k, v⟩ κ, p)
  · obtain ⟨k, v, κ, p, ht⟩ := hb
    have hn := ((hg.safe _ _ _ ht).unfold.base k v κ rfl _ _ (join_emp _)).1
    cases ho : M.step ⟨k, v⟩ p.1 with
    | none => exact (hn ho).elim
    | some O =>
      have finite := hc _ _ _ _ _ ht O ho
      choose C u he hd using (fun o : Res A (S.Ret k × W) => Res.exists_rep_disjoint o D)
      let f (o : Res A (S.Ret k × W)) :=
        (D ∪ supp (u o), σ.setThr t (κ (u o).1) ((u o).2, p.2))
      refine ⟨finite.toFinset.image f, fun B N σ' h hd' => ?_⟩
      obtain ⟨b, w, hr, hD, rfl⟩ := base_outcome hw (hp _) hk hf ht ho h hd'
      let o := Res.mk B (b, w)
      obtain ⟨π, fix, h₁, h₂⟩ := outcome_orbit hk ht (he o) hd' (hd o)
      exact ⟨π, fix, Finset.mem_image.mpr ⟨o, finite.mem_toFinset.mpr hr, by rw [hD, h₁, h₂]⟩⟩
  push Not at hb
  by_cases he : ∃ B N σ', Step M sem σ g t B N σ' ∧ Disjoint B D
  · obtain ⟨B, N, σ', h, hd⟩ := he
    obtain ⟨_, hg⟩ := hg.fits
    have ht : t ∈ D := FMap.dom_subset_of_supports
      (fun π fix => congrArg Cfg.pool (hk π fix)) h.mem_pool
    refine ⟨{(D ∪ N, σ')}, fun _ _ _ k kd => ?_⟩
    obtain ⟨π, fix, _, h₁, h₂⟩ := structural_orbit hm hs hg.good hk hf ht hb k h kd hd
    exact ⟨π, fix, by rw [Finset.map_union, FinPerm.map_eq_of_fixes fix, h₁, h₂]
                      exact Finset.mem_singleton_self _⟩
  exact ⟨∅, fun _ _ _ h hd => (he ⟨_, _, _, h, hd⟩).elim⟩

theorem choices_at (hw : NomSepAlg.W1 A W) (hp : ∀ a, M.PersAct a)
    (hm : M.Equivariant) (hs : ∀ (π : FinPerm A) φ p, p ∈ sem φ → π • p ∈ sem (π • φ))
    (hg : Good M sem D σ g) (hk : Supports (↑D : Set A) σ) (hf : supp g ⊆ D)
    (hc : FiniteChoices M σ) :
    ∃ s : Finset (Finset A × Cfg A S W F X), ∀ t B N σ', Step M sem σ g t B N σ' →
      Disjoint B D → ∃ π : FinPerm A, (∀ x ∈ D, π x = x) ∧
        ((D ∪ N).map π.toEmbedding, π • σ') ∈ s := by
  classical
  choose s h using actor_choices hw hp hm hs hg hk hf hc
  refine ⟨σ.pool.dom.biUnion s, fun t B N σ' ht hd => ?_⟩
  obtain ⟨π, fix, he⟩ := h t B N σ' ht hd
  exact ⟨π, fix, Finset.mem_biUnion.mpr ⟨t, ht.mem_pool, he⟩⟩

theorem finiteBranching (hw : NomSepAlg.W1 A W) (hp : ∀ a, M.PersAct a)
    (hm : M.Equivariant) (hs : ∀ (π : FinPerm A) φ p, p ∈ sem φ → π • p ∈ sem (π • φ))
    (hf : ∀ a w O, M.step a w = some O → O.Finite) : FiniteBranching M sem X := by
  intro D σ g hg hk he
  exact choices_at hw hp hm hs hg hk he fun _ _ _ _ _ _ _ ho => hf _ _ _ ho

end SSA.LocalDivergence.Proofs
