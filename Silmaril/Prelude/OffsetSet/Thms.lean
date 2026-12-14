module

public import Silmaril.Prelude.OffsetSet.Defs
import Silmaril.Proofs.Prelude.OffsetSet.Partition

/-! Canonical interpretations, byte and endpoint laws, and partition certificates. -/

@[expose] public section

namespace Silmaril

@[simp] theorem Span.ofPair_toPair (s : Span) : Span.ofPair s.toPair = s := rfl

@[simp] theorem Span.toPair_ofPair (p : Nat × Nat) : (Span.ofPair p).toPair = p := rfl

namespace OffsetSet

variable {α β : Type*}

@[simp] theorem mem_offsets_list (xs : List Span) (s : Span) : s ∈ offsets xs ↔ s ∈ xs :=
  Iff.rfl

@[simp] theorem mem_offsets_finset (xs : Finset Span) (s : Span) : s ∈ offsets xs ↔ s ∈ xs :=
  Iff.rfl

@[simp] theorem mem_offsets_pairs (ps : List (Nat × Nat)) (s : Span) :
    s ∈ offsets ps ↔ s.toPair ∈ ps := by
  change s ∈ ps.map Span.ofPair ↔ _
  simp only [List.mem_map, show ∀ p, Span.ofPair p = s ↔ p = s.toPair from
    fun p => Span.pairEquiv.symm_apply_eq, exists_eq_right]

@[simp] theorem mem_offsets_pairFinset (ps : Finset (Nat × Nat)) (s : Span) :
    s ∈ offsets ps ↔ s.toPair ∈ ps := by
  change s ∈ ps.image Span.ofPair ↔ _
  simp only [Finset.mem_image, show ∀ p, Span.ofPair p = s ↔ p = s.toPair from
    fun p => Span.pairEquiv.symm_apply_eq, exists_eq_right]

@[simp] theorem offsets_normalize (xs : List Span) : offsets (normalize xs) = offsets xs :=
  offsets_toSorted xs

@[simp] theorem offsets_ofFinset (xs : Finset Span) : offsets (ofFinset xs) = offsets xs :=
  offsets_toSorted xs

@[simp] theorem mem_toFinset [HasFiniteOffsets α] (x : α) (s : Span) :
    s ∈ toFinset x ↔ s ∈ offsets x :=
  List.mem_toFinset.trans (HasFiniteOffsets.spec x s)

theorem Sorted.nodup (x : Sorted) : x.spans.Nodup :=
  x.sorted.imp (by unfold lt; grind)

@[simp] theorem normalize_spans (x : Sorted) : normalize x.spans = x := by
  have h := (List.toFinset_sort le x.nodup).2 (x.sorted.imp fun h => Or.inl h)
  cases x
  simp only [normalize, ofFinset, h]

@[ext] theorem Sorted.ext {x y : Sorted} (h : offsets x = offsets y) : x = y := by
  have e : toFinset x = toFinset y := Finset.ext fun s => by simp [h]
  exact (normalize_spans x).symm.trans ((congrArg ofFinset e).trans (normalize_spans y))

@[ext] theorem SortedDisjoint.ext {x y : SortedDisjoint} (h : offsets x = offsets y) : x = y := by
  have e : x.layout = y.layout := Sorted.ext h
  cases x; cases y; cases e; rfl

theorem toSorted_eq_iff [HasFiniteOffsets α] [HasFiniteOffsets β] (x : α) (y : β) :
    toSorted x = toSorted y ↔ offsets x = offsets y := by
  rw [← offsets_toSorted x, ← offsets_toSorted y]
  exact ⟨congrArg offsets, Sorted.ext⟩

theorem toDisjoint_eq_iff [HasDisjointOffsets α] [HasDisjointOffsets β] (x : α) (y : β) :
    toDisjoint x = toDisjoint y ↔ offsets x = offsets y := by
  rw [← offsets_toDisjoint x, ← offsets_toDisjoint y]
  exact ⟨congrArg offsets, SortedDisjoint.ext⟩

section Laws

variable [HasOffsets α] [HasOffsets β] {x : α} {y : β} {lo hi : Nat}

theorem covered_congr (e : offsets x = offsets y) : covered x = covered y := by
  unfold covered
  rw [e]

theorem RightUnique.congr (h : RightUnique x) (e : offsets x = offsets y) : RightUnique y :=
  ⟨fun hs ht => h.unique (e.symm ▸ hs) (e.symm ▸ ht)⟩

theorem Positive.congr (h : Positive x) (e : offsets x = offsets y) : Positive y :=
  ⟨fun s hs => h.pos s (e.symm ▸ hs)⟩

theorem Fits.congr (h : Fits x lo hi) (e : offsets x = offsets y) : Fits y lo hi :=
  ⟨h.valid, fun s hs => h.within s (e.symm ▸ hs)⟩

theorem Partition.congr (h : Partition x lo hi) (e : offsets x = offsets y) :
    Partition y lo hi where
  valid := h.valid
  subset := covered_congr e ▸ h.subset
  covers := covered_congr e ▸ h.covers
  disjoint := h.disjoint.congr e

theorem fits_iff : Fits x lo hi ↔ lo ≤ hi ∧ ∀ s ∈ offsets x, lo ≤ s.start ∧ s.stop ≤ hi := by
  have end_eq (h : lo ≤ hi) : (Span.mk lo (hi - lo)).stop = hi := Nat.add_sub_of_le h
  exact ⟨fun h => ⟨h.valid, by simpa [Span.Within, end_eq h.valid] using h.within⟩,
    fun ⟨v, h⟩ => ⟨v, by simpa [Span.Within, end_eq v] using h⟩⟩

end Laws

theorem partition_of_contiguous {xs : List Span} {lo hi : Nat}
    (h : contiguous xs lo hi = true) : Partition xs lo hi :=
  Proofs.Prelude.OffsetSet.partition_of_contiguous xs lo hi h

theorem partition_of_check {xs : List Span} {lo hi : Nat}
    (h : checkPartition xs lo hi = true) : Partition xs lo hi :=
  partition_of_contiguous (Bool.and_eq_true_iff.mp h).1

theorem fits_of_check {xs : List Span} {lo hi : Nat}
    (h : checkPartition xs lo hi = true) : Fits xs lo hi :=
  fits_iff.mpr ⟨(partition_of_check h).valid, fun s hs =>
    of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 s hs)⟩

/-- Package a checked field list for reuse by other carriers. -/
def SortedDisjoint.ofCheck (xs : List Span) (lo hi : Nat)
    (h : checkPartition xs lo hi = true) : SortedDisjoint :=
  ⟨normalize xs, (partition_of_check h).disjoint.congr (offsets_normalize xs).symm⟩

@[simp] theorem offsets_ofCheck (xs : List Span) (lo hi : Nat)
    (h : checkPartition xs lo hi = true) :
    offsets (SortedDisjoint.ofCheck xs lo hi h) = offsets xs :=
  offsets_normalize xs

theorem partition_of_sorted_check [HasFiniteOffsets α] {x : α} {lo hi : Nat}
    (h : checkPartition (toSorted x).spans lo hi = true) : Partition x lo hi :=
  (partition_of_check h).congr (offsets_toSorted x)

theorem fits_of_sorted_check [HasFiniteOffsets α] {x : α} {lo hi : Nat}
    (h : checkPartition (toSorted x).spans lo hi = true) : Fits x lo hi :=
  (fits_of_check h).congr (offsets_toSorted x)

end OffsetSet
end Silmaril
