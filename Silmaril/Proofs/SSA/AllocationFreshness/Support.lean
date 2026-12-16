module

public import Silmaril.SSA.AllocationFreshness.Defs

/- New proofs for Neel Krishnaswami’s ssa-v2, lab-assertions.md §6.4 (C2).
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.AllocationFreshness

open Nom SepAlg Ref SSA.Std
open Silmaril.SSA.AssertionCompleteness (realize C2 heapStraight neg)
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}

private def zeros (D : Finset N) : Heap N :=
  ⟨D, fun x => if x ∈ D then some (.num 0) else none, fun x => by simp⟩

/-- Every fixed standard data context, including proof-only parameters,
has a uniform finite bound on the number of names in its support. -/
theorem Proofs.context_bound (Γ : Ctx sig) :
    ∃ k, ∀ γ : (model N).env Γ, (supp (𝔸 := N) γ).card ≤ k := by
  let P : Assn (model N) Γ := {
    sat γ := {zeros (supp γ)}
    smul_mem π γ w hw := by
      obtain rfl := Set.mem_singleton_iff.mp hw
      rw [Set.mem_singleton_iff, supp_smul]
      apply Heap.ext_val
      funext a
      rw [Heap.smul_val]
      simp only [zeros, FinPerm.mem_map]
      split <;> rfl }
  have he : HeapTypicality.Exact P := fun _ => Set.subsingleton_singleton
  obtain ⟨k, hk⟩ := HeapTypicality.named_iff_bounded.mp he.named
  exact ⟨k, fun γ => hk γ (zeros (supp γ)) rfl⟩

/-- Conversely one fixed ghost sort can cover any set of at most `k`
names, without requiring an equivariant enumeration. -/
theorem Proofs.covering_type (k : ℕ) :
    ∃ A : sig.Ty, ∀ D : Finset N, D.card ≤ k → ∃ a : (model N).ty A, D ⊆ supp a := by
  let P : Assn (model N) [] := {
    sat _ := {w | w.dom.card ≤ k}
    smul_mem π γ w hw := by simpa using hw }
  obtain ⟨A, Q, hQ, he⟩ := HeapTypicality.named_iff_bounded.mpr
    (show ∃ i, ∀ γ w, w ∈ P.sat γ → w.dom.card ≤ i from ⟨k, fun _ _ h => h⟩)
  refine ⟨A, fun D hd => ?_⟩
  have hw : zeros D ∈ Q.ex.sat .unit := by rw [he]; exact hd
  obtain ⟨a, ha⟩ := hw
  refine ⟨a, (Heap.dom_subset_supp (zeros D)).trans (supp_subset ?_)⟩
  intro π hπ
  have e : π • ((.unit, a) : (model N).env [A]) = (.unit, a) :=
    Prod.ext rfl (smul_eq_of_fixes_supp hπ)
  have := Q.smul_mem π _ _ ha
  rw [e] at this
  exact hQ _ this ha

end SSA.AllocationFreshness
