module

public import Silmaril.SSA.AllocationFreshness.Semantics.Thms
import Silmaril.SSA.Krishnaswami.Std.HeapAlongSteps.Thms

/- New proofs for Neel Krishnaswami’s ssa-v2, lab-assertions.md §6.4 (C2).
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.AllocationFreshness

open Nom SepAlg Ref SSA.Std
open Silmaril.SSA.AssertionCompleteness (realize C2 heapStraight neg)
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}

open HeapTypicality (effects)

variable {P : Assn (model N) Γ} {U : Assn (model N) (.base .loc :: Γ)} {φ : Fx}

/-- The assertion uses only points-to, the pointer constructor,
existential quantification, separating conjunction and complement. -/
theorem Proofs.unreferenced_iff (γ : (model N).env Γ) (x : N) (w : Heap N) :
    w ∈ (unreferenced (Γ := Γ)).sat (γ, x) ↔ x ∉ w.rng := by
  let p : Assn (model N) (.base .loc :: .base .loc :: Γ) :=
    pt (.var .z) (.pop (S := sig) .ptr (.var (.s .z)))
  have hp (y : N) : p.sat ((γ, x), y) = {Heap.single y (.name x)} := by
    simp only [p, pt, Model.val, Model.var]
    rfl
  change (¬ ∃ y, w ∈ (p.star .top).sat ((γ, x), y)) ↔ _
  rw [Heap.mem_rng]
  apply not_congr
  constructor
  · rintro ⟨y, h, g, hh, _, hj⟩
    rw [hp] at hh
    obtain rfl := Set.mem_singleton_iff.mp hh
    exact ⟨y, Heap.join_val hj (single_val_self _ _)⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, _, _, by rw [hp]; rfl, trivial, join_comm (join_erase_single hy)⟩

omit [Infinite N] in
private theorem rng_zero {w : Heap N} {x : N} (hx : x ∉ w.dom) :
    (w.set x (.num 0)).rng = w.rng := by
  ext b
  simp only [Heap.mem_rng]
  constructor
  · rintro ⟨y, h⟩
    rw [Heap.set_val] at h
    split at h
    · cases h
    · exact ⟨y, h⟩
  · rintro ⟨y, h⟩
    exact ⟨y, Heap.join_val (Heap.join_single hx _) h⟩

/-- The standard machine always returns an unreferenced address. -/
theorem Proofs.unreferenced_valid (P : Assn (model N) Γ) (φ : Fx) :
    EqReg (.arr _ unreferenced φ) (realize (model N) direct) (realize (model N) indirect) P := by
  apply valid_iff.mpr
  intro γ w _ x hw _
  rw [Heap.supp_eq, Finset.mem_union, not_or] at hw
  rw [Proofs.unreferenced_iff, rng_zero hw.1]
  exact hw.2

/-- The minimum number of exceptions needed per heap is exactly
the number of distinct dangling targets, counting each once. -/
theorem Proofs.exceptions_iff (P : Assn (model N) Γ) (k : ℕ) :
    Exceptions (N := N) (Γ := Γ) (l := .arr (.base .loc)) k
      (.arr _ unreferenced .one) P (fun _ => .num 0) (fun _ x => x) ↔
      ∀ γ w, w ∈ P.sat γ → (w.rng \ w.dom).card ≤ k := by
  constructor
  · intro he γ w hw
    obtain ⟨D, hd, hf⟩ := he γ w hw
    refine (Finset.card_le_card ?_).trans hd
    intro x h
    obtain ⟨hr, hx⟩ := Finset.mem_sdiff.mp h
    by_contra hn
    have he := (Proofs.unreferenced_iff γ x _).mp (hf x hx hn)
    rw [rng_zero hx] at he
    exact he hr
  · intro h γ w hw
    refine ⟨_, h γ w hw, fun x hx hn => (Proofs.unreferenced_iff γ x _).mpr ?_⟩
    rw [rng_zero hx]
    exact fun hr => hn (Finset.mem_sdiff.mpr ⟨hr, hx⟩)

/-- Sharp characterization for this post in the original calculus. -/
theorem Proofs.unreferenced_derivable_iff (P : Assn (model N) Γ) (φ : Fx) :
    Der (specs N) (effects N) (.eqReg (.arr _ unreferenced φ)
      (realize (model N) direct) (realize (model N) indirect) P) ↔
      ∃ k, ∀ γ w, w ∈ P.sat γ → (w.rng \ w.dom).card ≤ k := by
  exact derivable_iff.trans (exists_congr (Proofs.exceptions_iff P))

/-- Relative completeness at **every** exit assertion for this pair.
No bound on the heap domain or on internal pointers is needed. -/
theorem Proofs.all_posts_iff (P : Assn (model N) Γ) (φ : Fx) :
    (∀ U : Assn (model N) (.base .loc :: Γ),
      EqReg (.arr _ U φ) (realize (model N) direct) (realize (model N) indirect) P →
        Der (specs N) (effects N) (.eqReg (.arr _ U φ)
          (realize (model N) direct) (realize (model N) indirect) P)) ↔
      ∃ k, ∀ γ w, w ∈ P.sat γ → (w.rng \ w.dom).card ≤ k := by
  constructor
  · intro h
    exact (Proofs.unreferenced_derivable_iff P φ).mp (h _ (Proofs.unreferenced_valid P φ))
  · rintro ⟨k, hk⟩ U hv
    exact derivable_iff.mpr (uniform_of_dangling hk (valid_iff.mp hv))

end SSA.AllocationFreshness
