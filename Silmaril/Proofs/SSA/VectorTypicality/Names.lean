module

public import Silmaril.SSA.VectorTypicality.Names.Defs

/- New proofs for Neel Krishnaswami’s ssa-v2, §§4.10 and 6.4 of lab-assertions.md.
   See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.VectorTypicality

open Nom

variable {N : Type} [DecidableEq N]

theorem Proofs.names_map (π : FinPerm N) (ys : List N) :
    (ys.map π).toFinset = ys.toFinset.map π.toEmbedding := by
  induction ys with
  | nil => simp
  | cons y ys ih => simp [ih]

theorem Proofs.fresh_map (π : FinPerm N) {n : ℕ} {ys : List N} {D : Finset N}
    (hy : Fresh n ys D) : Fresh n (ys.map π) (D.map π.toEmbedding) := by
  refine ⟨by simpa using hy.1, hy.2.1.map π.injective, ?_⟩
  rw [Proofs.names_map, Finset.disjoint_map]
  exact hy.2.2

theorem Proofs.fresh_cons (n : ℕ) (y : N) (ys : List N) (D : Finset N) :
    Fresh (n + 1) (y :: ys) D ↔ y ∉ D ∧ Fresh n ys (insert y D) := by
  simp only [Fresh, List.length_cons, Nat.add_right_cancel_iff, List.nodup_cons, List.toFinset_cons,
    Finset.disjoint_insert_left, Finset.disjoint_insert_right, List.mem_toFinset]
  tauto

/-- Equality modulo restriction preserves the number of live bound names. -/
theorem Proofs.live_card [Infinite N] {X : Type} [Nominal N X] {x y : X} {B C : Finset N}
    (eq : Res.mk B x = Res.mk C y) : (B ∩ supp x).card = (C ∩ supp y).card := by
  obtain ⟨π, he, hh⟩ := Res.mk_eq_mk.mp eq
  change π • x = y at he
  have hmap : (B ∩ supp x).map π.toEmbedding = C ∩ supp y := by
    ext b
    rw [← he, ← map_supp, FinPerm.mem_map, Finset.mem_inter, Finset.mem_inter, FinPerm.mem_map]
    by_cases h : π⁻¹ b ∈ supp x
    · simpa [h] using (hh _ h).2
    · simp [h]
  rw [← hmap, Finset.card_map]

/-- Omit dead binders and pad with irrelevant fresh names without
changing the value or its nominal outcome. -/
theorem Proofs.representative [Infinite N] {X : Type} [Nominal N X] (x : X)
    {B D : Finset N} {n : ℕ} (hd : Disjoint B D) (hb : (B ∩ supp x).card ≤ n) :
    ∃ ys, Fresh n ys D ∧ Res.mk ys.toFinset x = Res.mk B x := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hb
  induction k with
  | zero =>
    let C := B ∩ supp x
    refine ⟨C.toList, ⟨by simp [C], C.nodup_toList, ?_⟩, ?_⟩
    · rw [Finset.toList_toFinset]
      exact hd.mono_left Finset.inter_subset_left
    · rw [Finset.toList_toFinset]
      exact Res.mk_congr fun i hi => by simp [C, hi]
  | succ k ih =>
    obtain ⟨ys, hy, eq⟩ := ih (Nat.le_add_right _ _)
    obtain ⟨y, hf⟩ := Infinite.exists_notMem_finset (D ∪ ys.toFinset ∪ supp x)
    simp only [Finset.mem_union, not_or] at hf
    refine ⟨y :: ys, (Proofs.fresh_cons _ _ _ _).mpr ⟨hf.1.1, hy.1, hy.2.1,
      Finset.disjoint_insert_right.mpr ⟨hf.1.2, hy.2.2⟩⟩, ?_⟩
    rw [← eq, List.toFinset_cons]
    exact Res.mk_congr fun i hi => by simp [show i ≠ y from fun e => hf.2 (e ▸ hi)]

end SSA.VectorTypicality
