module

public import Silmaril.SSA.RuleCorrespondence.Defs
public import Silmaril.SSA.Krishnaswami.Ref.Sound.Thms
public import Silmaril.SSA.Krishnaswami.Std.Specs.Thms

/-!
# Alternative loop syntax and name availability

New comparisons for Neel Krishnaswami's *ssa-v2*,
`notes/lab-assertions-issues.md` §§3–4. See `NOTICES/KrishnaswamiSSA`.
Unary fix is expressible in the pinned rules. Inhale that sees the
whole state changes the step relation.
-/

public section

namespace SSA.RuleCorrespondence.Proofs

open Ref Nom SepAlg
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type} [NomSepAlg 𝔸 W]
variable {X : Type} [Nominal 𝔸 X] (P : Fam 𝔸 X W) (w : W)

/-- Every adopted result is admitted by the proposed name policy. -/
theorem inhale_subset_state : inhaleSet P w ⊆ stateInhale P w := by
  rintro _ ⟨x, p, u, hp, hj, disj, rfl⟩
  refine ⟨x, p, u, hp, hj, ?_⟩
  congr 1
  ext a
  simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
  exact ⟨fun h => ⟨h.1, h.2, Finset.disjoint_left.mp disj (Finset.mem_sdiff.mpr h)⟩,
    fun h => ⟨h.1, h.2.1⟩⟩

/-- With the proposed policy, existence of a compatible witness suffices
without (W2). -/
theorem stateInhale_iff : (stateInhale P w).Nonempty ↔ ∃ x p u, p ∈ P.sat x ∧ Join w p u := by
  constructor
  · rintro ⟨_, x, p, u, h, j, _⟩
    exact ⟨x, p, u, h, j⟩
  · rintro ⟨x, p, u, h, j⟩
    exact ⟨_, x, p, u, h, j, rfl⟩

private theorem free_ne_bound {x y : 𝔸} {w u : W} {B : Finset 𝔸} (hy : y ∈ B) :
    Res.mk (∅ : Finset 𝔸) (x, w) ≠ Res.mk B (y, u) := by
  intro e
  obtain ⟨π, hp, hf⟩ := Res.mk_eq_mk.mp e
  have eq : π x = y := congrArg Prod.fst hp
  have hx : x ∈ supp (𝔸 := 𝔸) (x, w) := by rw [supp_prod, supp_name]; simp
  have contra := (hf x hx).2.mpr (eq.symm ▸ hy)
  exact Finset.notMem_empty _ contra

/-- Empty ownership, arbitrary external cell at `a` and a location
witness for emp. The alternative can return the frame address *free*.
Neither ordinary inhale nor fresh name generation admits this result. -/
theorem frame_name (a : 𝔸) :
    let P : Fam 𝔸 𝔸 (Heap 𝔸) := (Assn.emp : Assn (Std.model 𝔸) [.base .loc]).fam .unit
    let g := Heap.single a (.num 0)
    let o := Res.mk (∅ : Finset 𝔸) (a, g)
    o ∈ stateInhale P g ∧ o ∉ inhaleSet P g ∧ o ∉ newSet g := by
  intro P g o
  have ha : a ∈ supp (𝔸 := 𝔸) g := by rw [show g = Heap.single a (.num 0) from rfl, Heap.supp_single]; simp
  have hp : supp (𝔸 := 𝔸) P = ∅ := by
    apply Finset.subset_empty.mp
    exact (Assn.supp_fam (Assn.emp : Assn (Std.model 𝔸) [.base .loc]) .unit).trans (by rw [Std.supp_punit])
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨a, emp, g, rfl, join_emp g, ?_⟩
    rw [supp_prod, supp_name, NomSepAlg.supp_emp, Finset.union_empty, hp, Finset.empty_union,
      Finset.sdiff_eq_empty_iff_subset.mpr (Finset.singleton_subset_iff.mpr ha)]
  · rintro ⟨y, p, u, _, _, _, e⟩
    apply free_ne_bound _ e
    rw [hp, Finset.sdiff_empty, supp_prod, supp_name]
    simp
  · rintro ⟨y, _, e⟩
    exact free_ne_bound (Finset.mem_singleton_self _) e

end SSA.RuleCorrespondence.Proofs
