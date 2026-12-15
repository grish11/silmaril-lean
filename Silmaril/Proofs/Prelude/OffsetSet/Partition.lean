module

public import Silmaril.Prelude.OffsetSet.Defs

/-! Soundness of the field-by-field cursor check. -/

public section

namespace Silmaril.Proofs.Prelude.OffsetSet

open Silmaril.OffsetSet

private theorem prepend {s : Span} {xs : List Span} {lo mid hi : Nat}
    (ordered : lo ≤ mid) (head : bytes s = Set.Ico lo mid)
    (tail : Partition xs mid hi) : Partition (s :: xs) lo hi := by
  have right : mid ≤ hi := tail.valid
  have lower {t : Span} {i : Nat} (ht : t ∈ xs) (hit : i ∈ bytes t) : mid ≤ i :=
    (tail.subset ⟨t, ht, hit⟩).1
  have upper {i : Nat} (his : i ∈ bytes s) : i < mid := (head ▸ his).2
  refine { valid := ordered.trans right, subset := ?_, covers := ?_, disjoint := ⟨?_⟩ }
  · rintro i ⟨t, ht, hit⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · have h := head ▸ hit
      exact ⟨h.1, h.2.trans_le right⟩
    · have h := tail.subset ⟨t, ht, hit⟩
      exact ⟨ordered.trans h.1, h.2⟩
  · intro i hi'
    by_cases h : i < mid
    · exact ⟨s, List.mem_cons_self, head.symm ▸ ⟨hi'.1, h⟩⟩
    · obtain ⟨t, ht, hit⟩ := tail.covers ⟨Nat.le_of_not_gt h, hi'.2⟩
      exact ⟨t, List.mem_cons_of_mem _ ht, hit⟩
  · intro a b i ha hb hia hib
    rcases List.mem_cons.mp ha with rfl | haT <;> rcases List.mem_cons.mp hb with rfl | hbT
    · rfl
    · exact ((upper hia).not_ge (lower hbT hib)).elim
    · exact ((upper hib).not_ge (lower haT hia)).elim
    · exact tail.disjoint.unique haT hbT hia hib

theorem partition_of_contiguous (xs : List Span) (lo hi : Nat)
    (h : contiguous xs lo hi = true) : Partition xs lo hi := by
  induction xs generalizing lo with
  | nil =>
    have e : lo = hi := beq_iff_eq.mp h
    subst hi
    refine { valid := le_rfl, subset := ?_, covers := ?_, disjoint := ⟨?_⟩ }
    · rintro i ⟨s, hs, _⟩
      exact (List.not_mem_nil hs).elim
    · rintro i ⟨hl, hr⟩
      exact (hr.not_ge hl).elim
    · intro a b i ha
      exact (List.not_mem_nil ha).elim
  | cons s xs ih =>
    by_cases hz : s.length = 0
    · simp only [contiguous, hz, ↓reduceIte] at h
      exact prepend le_rfl (by simp [bytes, Span.stop, hz]) (ih lo h)
    · simp only [contiguous, hz, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, h⟩ := h
      exact prepend (Nat.le_add_right _ _) rfl (ih s.stop h)

end Silmaril.Proofs.Prelude.OffsetSet
