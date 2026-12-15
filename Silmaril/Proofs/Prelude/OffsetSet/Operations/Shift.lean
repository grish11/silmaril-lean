module

public import Silmaril.Prelude.OffsetSet.Operations.Shift.Defs

/-! Transport through the injective translations of fields and byte positions. -/

public section

namespace Silmaril.Proofs.Prelude.OffsetSet.Operations

open Silmaril.OffsetSet Silmaril.OffsetSet.Operations

variable {α β : Type*}

theorem ico_shift (d lo hi : Nat) :
    Set.Ico (d + lo) (d + hi) = (d + ·) '' Set.Ico lo hi := by
  ext i
  constructor
  · rintro ⟨a, b⟩
    exact ⟨i - d, ⟨by omega, by omega⟩, Nat.add_sub_of_le (by omega)⟩
  · rintro ⟨j, ⟨a, b⟩, rfl⟩
    exact ⟨Nat.add_le_add_left a _, Nat.add_lt_add_left b _⟩

theorem bytes_shiftSpan (d : Nat) (s : Span) :
    bytes (shiftSpan d s) = (d + ·) '' bytes s := by
  unfold bytes
  rw [stop_shiftSpan, ← ico_shift]
  rfl

section Transport
variable [HasOffsets α] [HasOffsets β] {x : α} {y : β} {d lo hi : Nat}
  (e : offsets y = shift d x)
include e

theorem covered_shift : covered y = (d + ·) '' covered x := by
  ext i
  simp only [covered, Set.mem_ofPred_eq, e, shift, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, hi'⟩
    rw [bytes_shiftSpan] at hi'
    obtain ⟨j, hj, rfl⟩ := hi'
    exact ⟨j, ⟨s, hs, hj⟩, rfl⟩
  · rintro ⟨j, ⟨s, hs, hj⟩, rfl⟩
    exact ⟨_, ⟨s, hs, rfl⟩, (bytes_shiftSpan d s).symm ▸ ⟨j, hj, rfl⟩⟩

theorem disjoint_shift_iff : PairwiseDisjoint y ↔ PairwiseDisjoint x := by
  constructor
  · intro h
    refine ⟨fun {s t i} hs ht a b => shiftSpan_injective d ?_⟩
    exact h.unique (i := d + i) (e.symm ▸ ⟨s, hs, rfl⟩) (e.symm ▸ ⟨t, ht, rfl⟩)
      ((bytes_shiftSpan d s).symm ▸ ⟨i, a, rfl⟩) ((bytes_shiftSpan d t).symm ▸ ⟨i, b, rfl⟩)
  · intro h
    refine ⟨fun {s t i} hs ht a b => ?_⟩
    rw [e] at hs ht
    obtain ⟨s, hs, rfl⟩ := hs
    obtain ⟨t, ht, rfl⟩ := ht
    rw [bytes_shiftSpan] at a b
    obtain ⟨j, hj, rfl⟩ := a
    obtain ⟨k, hk, eq⟩ := b
    exact congrArg _ (h.unique hs ht hj (Nat.add_left_cancel eq ▸ hk))

theorem coversByOne_shift_iff : CoversByOne y (d + lo) (d + hi) ↔ CoversByOne x lo hi := by
  have sub (s) : Set.Ico (d + lo) (d + hi) ⊆ bytes (shiftSpan d s) ↔
      Set.Ico lo hi ⊆ bytes s := by
    rw [ico_shift, bytes_shiftSpan, Set.image_subset_image_iff (fun _ _ => Nat.add_left_cancel)]
  constructor
  · intro h
    obtain ⟨t, ht, inc⟩ := h.witness
    rw [e] at ht
    obtain ⟨s, hs, rfl⟩ := ht
    exact ⟨Nat.le_of_add_le_add_left h.valid, s, hs, (sub s).mp inc⟩
  · intro h
    obtain ⟨s, hs, inc⟩ := h.witness
    exact ⟨Nat.add_le_add_left h.valid _, _, e.symm ▸ ⟨s, hs, rfl⟩, (sub s).mpr inc⟩

theorem singleton_shift_iff : Singleton y (d + lo) (d + hi) ↔ Singleton x lo hi := by
  have target : ({⟨d + lo, d + hi - (d + lo)⟩} : Set Span) =
      shiftSpan d '' {⟨lo, hi - lo⟩} := by simp [shiftSpan]; omega
  constructor
  · intro h
    exact ⟨Nat.le_of_add_le_add_left h.valid,
      Set.image_injective.mpr (shiftSpan_injective d) (e.symm.trans (h.eq_singleton.trans target))⟩
  · intro h
    exact ⟨Nat.add_le_add_left h.valid _, by rw [e, shift, h.eq_singleton, target]⟩

theorem startsWithin_shift_iff : StartsWithin y (d + lo) (d + hi) ↔ StartsWithin x lo hi := by
  have eq : (∀ s ∈ offsets y, s.start ∈ Set.Icc (d + lo) (d + hi)) ↔
      ∀ s ∈ offsets x, s.start ∈ Set.Icc lo hi := by simp [e, shift, shiftSpan]
  exact ⟨fun h => ⟨Nat.le_of_add_le_add_left h.valid, eq.mp h.bounds⟩,
    fun h => ⟨Nat.add_le_add_left h.valid _, eq.mpr h.bounds⟩⟩

theorem offsetsWithin_shift_iff : OffsetsWithin y (d + lo) (d + hi) ↔ OffsetsWithin x lo hi := by
  have eq : (∀ s ∈ offsets y, s.start ∈ Set.Ico (d + lo) (d + hi)) ↔
      ∀ s ∈ offsets x, s.start ∈ Set.Ico lo hi := by simp [e, shift, shiftSpan]
  exact ⟨fun h => ⟨Nat.le_of_add_le_add_left h.valid, eq.mp h.bounds⟩,
    fun h => ⟨Nat.add_le_add_left h.valid _, eq.mpr h.bounds⟩⟩

theorem bytesWithin_shift_iff : BytesWithin y (d + lo) (d + hi) ↔ BytesWithin x lo hi := by
  have eq : covered y ⊆ Set.Ico (d + lo) (d + hi) ↔ covered x ⊆ Set.Ico lo hi := by
    rw [covered_shift e, ico_shift, Set.image_subset_image_iff (fun _ _ => Nat.add_left_cancel)]
  exact ⟨fun h => ⟨Nat.le_of_add_le_add_left h.valid, eq.mp h.subset⟩,
    fun h => ⟨Nat.add_le_add_left h.valid _, eq.mpr h.subset⟩⟩

theorem covers_shift_iff : Covers y (d + lo) (d + hi) ↔ Covers x lo hi := by
  have eq : Set.Ico (d + lo) (d + hi) ⊆ covered y ↔ Set.Ico lo hi ⊆ covered x := by
    rw [covered_shift e, ico_shift, Set.image_subset_image_iff (fun _ _ => Nat.add_left_cancel)]
  exact ⟨fun h => ⟨Nat.le_of_add_le_add_left h.valid, eq.mp h.covers⟩,
    fun h => ⟨Nat.add_le_add_left h.valid _, eq.mpr h.covers⟩⟩

end Transport

theorem rebase_spec [HasFiniteOffsets α] (d : Nat) (x : α) (y : Sorted) :
    rebase? d x = some y ↔ shift d y = offsets x := by
  have valid : (toSorted x).spans.all (fun s => decide (d ≤ s.start)) = true ↔
      ∀ s ∈ offsets x, d ≤ s.start := by simp [List.all_eq_true, HasFiniteOffsets.spec]
  unfold rebase?
  dsimp only
  split
  · rename_i h
    let back := normalize ((toSorted x).spans.map fun s => Span.mk (s.start - d) s.length)
    have undo {s : Span} (hs : s ∈ offsets x) :
        shiftSpan d ⟨s.start - d, s.length⟩ = s := by
      simp [shiftSpan, Nat.add_sub_of_le (valid.mp h s hs)]
    have hb : shift d back = offsets x := by
      ext t
      simp only [shift, back, offsets_normalize, Set.mem_image, mem_offsets_list, List.mem_map,
        HasFiniteOffsets.spec]
      constructor
      · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
        rwa [undo hs]
      · intro ht
        exact ⟨_, ⟨t, ht, rfl⟩, undo ht⟩
    change some back = some y ↔ _
    rw [Option.some.injEq, ← hb]
    exact ⟨fun eq => eq ▸ rfl, fun eq =>
      Sorted.ext (Set.image_injective.mpr (shiftSpan_injective d) eq.symm)⟩
  · rename_i h
    constructor
    · intro eq
      cases eq
    · intro eq
      apply False.elim
      apply h
      apply valid.mpr
      rw [← eq]
      rintro _ ⟨s, _, rfl⟩
      exact Nat.le_add_right _ _

end Silmaril.Proofs.Prelude.OffsetSet.Operations
