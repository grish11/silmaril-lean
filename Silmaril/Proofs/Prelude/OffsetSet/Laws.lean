module

public import Silmaril.Prelude.OffsetSet.Defs

/-! Passing between pointwise byte coverage and endpoints. -/

public section

namespace Silmaril.Proofs.Prelude.OffsetSet

open Silmaril.OffsetSet

variable {α : Type*} [HasOffsets α] {x : α} {lo hi : Nat}

theorem bytes_subset_iff (s : Span) :
    bytes s ⊆ Set.Ico lo hi ↔ s.length = 0 ∨ lo ≤ s.start ∧ s.stop ≤ hi := by
  constructor
  · intro h
    by_cases hz : s.length = 0
    · exact Or.inl hz
    have pos : s.start < s.stop := by unfold Span.stop; omega
    have first := (h ⟨le_rfl, pos⟩).1
    have last := (h (show s.stop - 1 ∈ bytes s from ⟨by omega, by omega⟩)).2
    exact Or.inr ⟨first, by omega⟩
  · rintro (hz | ⟨hl, hr⟩) i ⟨ha, hb⟩
    · unfold Span.stop at hb
      omega
    · exact ⟨hl.trans ha, hb.trans_le hr⟩

theorem fits_iff_bytesWithin_startsWithin :
    Fits x lo hi ↔ BytesWithin x lo hi ∧ StartsWithin x lo hi := by
  constructor
  · intro h
    have bounds (s) (hs : s ∈ offsets x) : lo ≤ s.start ∧ s.stop ≤ hi := by
      simpa [Span.Within, Span.stop, Nat.add_sub_of_le h.valid] using h.within s hs
    refine ⟨⟨h.valid, ?_⟩, ⟨h.valid, ?_⟩⟩
    · rintro i ⟨s, hs, his⟩
      exact (bytes_subset_iff s).2 (Or.inr (bounds s hs)) his
    · intro s hs
      have h := bounds s hs
      exact ⟨h.1, (Nat.le_add_right _ _).trans h.2⟩
  · rintro ⟨b, a⟩
    refine ⟨b.valid, fun s hs => ?_⟩
    have inc : bytes s ⊆ Set.Ico lo hi := fun _ hi' => b.subset ⟨s, hs, hi'⟩
    rcases (bytes_subset_iff s).mp inc with hz | h
    · simpa [Span.Within, Span.stop, hz, Nat.add_sub_of_le b.valid] using a.bounds s hs
    · simpa [Span.Within, Span.stop, Nat.add_sub_of_le b.valid] using h

theorem singleton_partition (h : Singleton x lo hi) : Partition x lo hi := by
  have mem (s : Span) : s ∈ offsets x ↔ s = ⟨lo, hi - lo⟩ := by simp [h.eq_singleton]
  have full : bytes ⟨lo, hi - lo⟩ = Set.Ico lo hi := by
    simp [bytes, Span.stop, Nat.add_sub_of_le h.valid]
  refine { valid := h.valid, subset := ?_, covers := ?_, disjoint := ⟨?_⟩ }
  · rintro i ⟨s, hs, his⟩
    rwa [(mem s).mp hs, full] at his
  · intro i hi'
    exact ⟨_, (mem _).mpr rfl, full.symm ▸ hi'⟩
  · intro s t i hs ht _ _
    exact ((mem s).mp hs).trans ((mem t).mp ht).symm

theorem disjoint_bytes_iff (s t : Span) :
    Disjoint (bytes s) (bytes t) ↔
      s.length = 0 ∨ t.length = 0 ∨ s.stop ≤ t.start ∨ t.stop ≤ s.start := by
  rw [Set.disjoint_left]
  simp only [bytes, Set.mem_Ico, Span.stop]
  constructor
  · intro h
    have := @h s.start
    have := @h t.start
    omega
  · intro h i
    omega

end Silmaril.Proofs.Prelude.OffsetSet
