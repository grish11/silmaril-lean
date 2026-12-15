module

public import Silmaril.Prelude.OffsetSet.Operations.Gaps.Defs

/-! The cursor bounds only positive unconsumed fields. A marker in the middle
of an occupied field can therefore remain in the unconsumed suffix. -/

public section

namespace Silmaril.Proofs.Prelude.OffsetSet.Operations

open Silmaril.OffsetSet Silmaril.OffsetSet.Operations

private theorem covered_cons (s : Span) (xs : List Span) :
    covered (s :: xs) = bytes s ∪ covered xs := by
  ext i
  simp [covered, or_and_right, exists_or]

private theorem covered_prependGap (lo mid : Nat) (xs : List Span) :
    covered (prependGap lo mid xs) = Set.Ico lo mid ∪ covered xs := by
  unfold prependGap
  split
  · rename_i h
    simp [covered_cons, bytes, Span.stop, Nat.add_sub_of_le h.le]
  · rename_i h
    simp [Set.Ico_eq_empty h]

private structure Ready (lo : Nat) (xs : List Span) : Prop where
  lower : ∀ s ∈ xs, lo ≤ s.start
  sorted : xs.Pairwise lt
  positive : Positive xs
  disjoint : PairwiseDisjoint xs

private theorem Ready.prepend {lo mid next : Nat} {xs : List Span}
    (h : Ready next xs) (ordered : lo ≤ mid) (sep : mid ≤ next) :
    Ready lo (prependGap lo mid xs) := by
  have lower (s : Span) (hs : s ∈ xs) := sep.trans (h.lower s hs)
  unfold prependGap
  split
  · rename_i nonempty
    let g := Span.mk lo (mid - lo)
    have stop : g.stop = mid := Nat.add_sub_of_le ordered
    change Ready lo (g :: xs)
    refine ⟨?_, List.pairwise_cons.mpr ⟨?_, h.sorted⟩, ⟨?_⟩, ⟨?_⟩⟩
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | ht
      · exact le_rfl
      · exact ordered.trans (lower s ht)
    · exact fun s hs => Or.inl (nonempty.trans_le (lower s hs))
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | ht
      · exact Nat.sub_pos_of_lt nonempty
      · exact h.positive.pos s ht
    · intro s t i hs ht a b
      have apart {s} (hs : s ∈ xs) (a : i ∈ bytes g) (b : i ∈ bytes s) : False :=
        (stop ▸ a.2).not_ge ((lower s hs).trans b.1)
      rcases List.mem_cons.mp hs with rfl | hs' <;> rcases List.mem_cons.mp ht with rfl | ht'
      · rfl
      · exact (apart ht' a b).elim
      · exact (apart hs' b a).elim
      · exact h.disjoint.unique hs' ht' a b
  · exact ⟨fun s hs => ordered.trans (lower s hs), h.sorted, h.positive, h.disjoint⟩

private theorem scan (xs : List Span) (lo hi : Nat) (valid : lo ≤ hi)
    (sorted : xs.Pairwise lt) (disj : PairwiseDisjoint xs)
    (bounds : ∀ s ∈ xs, 0 < s.length → lo ≤ s.start ∧ s.stop ≤ hi) :
    Ready lo (gapRows xs lo hi) ∧ covered (gapRows xs lo hi) = Set.Ico lo hi \ covered xs := by
  induction xs generalizing lo with
  | nil =>
    have empty : Ready hi [] := ⟨by simp, by simp, ⟨by simp⟩, ⟨by simp⟩⟩
    refine ⟨empty.prepend valid le_rfl, ?_⟩
    rw [gapRows, covered_prependGap]
    simp [covered]
  | cons s xs ih =>
    obtain ⟨before, sorted⟩ := List.pairwise_cons.mp sorted
    have tail : PairwiseDisjoint xs :=
      ⟨fun a b => disj.unique (List.mem_cons_of_mem _ a) (List.mem_cons_of_mem _ b)⟩
    have rest t (ht : t ∈ xs) := bounds t (List.mem_cons_of_mem s ht)
    rw [gapRows, covered_cons]
    split
    · rename_i hz
      have empty : bytes s = ∅ := by simp [bytes, Span.stop, hz]
      rw [empty, Set.empty_union]
      exact ih lo valid sorted tail rest
    · rename_i hz
      obtain ⟨left, right⟩ := bounds s List.mem_cons_self (Nat.pos_of_ne_zero hz)
      have after (t : Span) (ht : t ∈ xs) (pos : 0 < t.length) :
          s.stop ≤ t.start ∧ t.stop ≤ hi := by
        have ord := before t ht
        have ne : s ≠ t := by intro eq; simp [lt, eq] at ord
        have sep := (pairwiseDisjoint_iff.mp disj) List.mem_cons_self
          (List.mem_cons_of_mem s ht) ne
        have := (disjoint_bytes_iff s t).mp sep
        refine ⟨?_, (rest t ht pos).2⟩
        unfold lt at ord
        unfold Span.stop at *
        omega
      obtain ⟨ready, cov⟩ := ih s.stop right sorted tail after
      have start_le : s.start ≤ s.stop := Nat.le_add_right _ _
      refine ⟨ready.prepend left start_le, ?_⟩
      rw [covered_prependGap, cov]
      ext i
      have lower : i ∈ covered xs → s.stop ≤ i := by
        rintro ⟨t, ht, a, b⟩
        have pos : 0 < t.length := by unfold Span.stop at b; omega
        exact (after t ht pos).1.trans a
      simp only [Set.mem_union, Set.mem_sdiff, Set.mem_Ico, bytes]
      by_cases h : i ∈ covered xs <;> simp only [h] at lower ⊢ <;> grind

theorem gapRows_spec (x : SortedDisjoint) (lo hi : Nat) (h : Fits x lo hi) :
    let gs := gapRows x.layout.spans lo hi
    gs.Pairwise lt ∧ Positive gs ∧ PairwiseDisjoint gs ∧
      covered gs = Set.Ico lo hi \ covered x := by
  obtain ⟨ok, cov⟩ := scan x.layout.spans lo hi h.valid x.layout.sorted
    (x.disjoint.congr rfl) (fun s hs _ => (fits_iff.mp h).2 s hs)
  exact ⟨ok.sorted, ok.positive, ok.disjoint, cov⟩

end Silmaril.Proofs.Prelude.OffsetSet.Operations
