module

public import Silmaril.Prelude.OffsetSet.Defs
import Silmaril.Proofs.Prelude.OffsetSet.Laws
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

@[simp] theorem offsets_toFinset [HasFiniteOffsets α] (x : α) :
    offsets (toFinset x) = offsets x := Set.ext (mem_toFinset x)

theorem offsets_finite [HasFiniteOffsets α] (x : α) : (offsets x).Finite := by
  rw [← show (toFinset x : Set Span) = offsets x from Set.ext (mem_toFinset x)]
  unfold Set.Finite
  infer_instance

theorem toSorted_list (xs : List Span) : toSorted xs = normalize xs := rfl

theorem toSorted_pairs (ps : List (Nat × Nat)) :
    toSorted ps = normalize (ps.map Span.ofPair) := rfl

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

/-- Certify the normalized order without reducing merge sort in the kernel. -/
theorem spans_eq_of_sorted [HasFiniteOffsets α] {x : α} {xs : List Span}
    (sorted : xs.Pairwise lt) (same : offsets x = offsets xs) : (toSorted x).spans = xs :=
  congrArg Sorted.spans (Sorted.ext (y := ⟨xs, sorted⟩) ((offsets_toSorted x).trans same))

/-- Changing between the two finite carriers loses no information. -/
def finsetEquiv : Finset Span ≃ Sorted where
  toFun := ofFinset
  invFun := toFinset
  left_inv xs := Finset.sort_toFinset xs le
  right_inv := normalize_spans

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

theorem StartsWithin.congr (h : StartsWithin x lo hi) (e : offsets x = offsets y) :
    StartsWithin y lo hi :=
  ⟨h.valid, fun s hs => h.bounds s (e.symm ▸ hs)⟩

theorem OffsetsWithin.congr (h : OffsetsWithin x lo hi) (e : offsets x = offsets y) :
    OffsetsWithin y lo hi :=
  ⟨h.valid, fun s hs => h.bounds s (e.symm ▸ hs)⟩

theorem BytesWithin.congr (h : BytesWithin x lo hi) (e : offsets x = offsets y) :
    BytesWithin y lo hi :=
  ⟨h.valid, covered_congr e ▸ h.subset⟩

theorem Covers.congr (h : Covers x lo hi) (e : offsets x = offsets y) : Covers y lo hi :=
  ⟨h.valid, covered_congr e ▸ h.covers⟩

theorem CoversByOne.congr (h : CoversByOne x lo hi) (e : offsets x = offsets y) :
    CoversByOne y lo hi :=
  ⟨h.valid, e ▸ h.witness⟩

theorem Singleton.congr (h : Singleton x lo hi) (e : offsets x = offsets y) :
    Singleton y lo hi :=
  ⟨h.valid, e.symm.trans h.eq_singleton⟩

theorem ExactCover.congr (h : ExactCover x lo hi) (e : offsets x = offsets y) :
    ExactCover y lo hi where
  toBytesWithin := h.toBytesWithin.congr e
  covers := covered_congr e ▸ h.covers

theorem Partition.congr (h : Partition x lo hi) (e : offsets x = offsets y) :
    Partition y lo hi where
  toExactCover := h.toExactCover.congr e
  disjoint := h.disjoint.congr e

theorem fits_iff : Fits x lo hi ↔ lo ≤ hi ∧ ∀ s ∈ offsets x, lo ≤ s.start ∧ s.stop ≤ hi := by
  have end_eq (h : lo ≤ hi) : (Span.mk lo (hi - lo)).stop = hi := Nat.add_sub_of_le h
  exact ⟨fun h => ⟨h.valid, by simpa [Span.Within, end_eq h.valid] using h.within⟩,
    fun ⟨v, h⟩ => ⟨v, by simpa [Span.Within, end_eq v] using h⟩⟩

theorem fitsUpTo_iff : FitsUpTo x hi ↔ ∀ s ∈ offsets x, s.Fits hi := by
  simp [FitsUpTo, fits_iff, Span.Fits]

theorem bytes_subset_iff (s : Span) :
    bytes s ⊆ Set.Ico lo hi ↔ s.length = 0 ∨ lo ≤ s.start ∧ s.stop ≤ hi :=
  Proofs.Prelude.OffsetSet.bytes_subset_iff s

theorem fits_iff_bytesWithin_startsWithin :
    Fits x lo hi ↔ BytesWithin x lo hi ∧ StartsWithin x lo hi :=
  Proofs.Prelude.OffsetSet.fits_iff_bytesWithin_startsWithin

theorem Fits.bytesWithin (h : Fits x lo hi) : BytesWithin x lo hi :=
  (fits_iff_bytesWithin_startsWithin.mp h).1

theorem Fits.startsWithin (h : Fits x lo hi) : StartsWithin x lo hi :=
  (fits_iff_bytesWithin_startsWithin.mp h).2

theorem OffsetsWithin.startsWithin (h : OffsetsWithin x lo hi) : StartsWithin x lo hi :=
  ⟨h.valid, fun s hs => ⟨(h.bounds s hs).1, (h.bounds s hs).2.le⟩⟩

theorem BytesWithin.offsetsWithin (h : BytesWithin x lo hi) (p : Positive x) :
    OffsetsWithin x lo hi :=
  ⟨h.valid, fun s hs => h.subset ⟨s, hs, le_rfl, Nat.lt_add_of_pos_right (p.pos s hs)⟩⟩

theorem BytesWithin.fits (h : BytesWithin x lo hi) (p : Positive x) : Fits x lo hi :=
  fits_iff_bytesWithin_startsWithin.mpr ⟨h, (h.offsetsWithin p).startsWithin⟩

theorem CoversByOne.covers (h : CoversByOne x lo hi) : Covers x lo hi := by
  obtain ⟨s, hs, inc⟩ := h.witness
  exact ⟨h.valid, fun _ hi' => ⟨s, hs, inc hi'⟩⟩

theorem exactCover_iff : ExactCover x lo hi ↔ lo ≤ hi ∧ covered x = Set.Ico lo hi :=
  ⟨fun h => ⟨h.valid, Set.Subset.antisymm h.subset h.covers⟩,
    fun ⟨v, e⟩ => { valid := v, subset := e.subset, covers := e.superset }⟩

theorem singleton_iff : Singleton x lo hi ↔
    ∃ s, Span.ofBounds lo hi = some s ∧ offsets x = {s} := by
  unfold Span.ofBounds
  split <;> simp_all <;> grind [Singleton]

theorem Singleton.coversByOne (h : Singleton x lo hi) : CoversByOne x lo hi :=
  ⟨h.valid, ⟨lo, hi - lo⟩, by simp [h.eq_singleton],
    by simp [bytes, Span.stop, Nat.add_sub_of_le h.valid]⟩

theorem Singleton.fits (h : Singleton x lo hi) : Fits x lo hi :=
  ⟨h.valid, by simp [h.eq_singleton, Span.Within]⟩

theorem Singleton.partition (h : Singleton x lo hi) : Partition x lo hi :=
  Proofs.Prelude.OffsetSet.singleton_partition h

theorem disjoint_bytes_iff (s t : Span) :
    Disjoint (bytes s) (bytes t) ↔
      s.length = 0 ∨ t.length = 0 ∨ s.stop ≤ t.start ∨ t.stop ≤ s.start :=
  Proofs.Prelude.OffsetSet.disjoint_bytes_iff s t

theorem pairwiseDisjoint_iff :
    PairwiseDisjoint x ↔ (offsets x).PairwiseDisjoint bytes :=
  ⟨fun h _ hs _ ht ne => Set.disjoint_left.mpr (fun _ a b => ne (h.unique hs ht a b)),
    fun h => ⟨fun hs ht a b => by_contra fun ne => Set.disjoint_left.mp (h hs ht ne) a b⟩⟩

theorem PairwiseDisjoint.rightUnique (h : PairwiseDisjoint x) (p : Positive x) :
    RightUnique x :=
  ⟨fun {s t} hs ht e => h.unique hs ht (show s.start ∈ bytes s from
    ⟨le_rfl, Nat.lt_add_of_pos_right (p.pos s hs)⟩)
    (e.symm ▸ ⟨le_rfl, Nat.lt_add_of_pos_right (p.pos t ht)⟩)⟩

theorem partition_iff : Partition x lo hi ↔ ExactCover x lo hi ∧ PairwiseDisjoint x :=
  ⟨fun h => ⟨h.toExactCover, h.disjoint⟩,
    fun ⟨c, d⟩ => { toExactCover := c, disjoint := d }⟩

theorem Partition.existsUnique (h : Partition x lo hi) {i : Nat} (hi' : i ∈ Set.Ico lo hi) :
    ∃! s, s ∈ offsets x ∧ i ∈ bytes s := by
  obtain ⟨s, hs, his⟩ := h.covers hi'
  exact ⟨s, ⟨hs, his⟩, fun _ ht => h.disjoint.unique ht.1 hs ht.2 his⟩

end Laws

instance (s t : Span) : Decidable (Disjoint (bytes s) (bytes t)) :=
  decidable_of_iff _ (disjoint_bytes_iff s t).symm

/-- For sparse layouts, compare the endpoints of distinct pairs. The contiguous
partition checker below avoids the quadratic number of comparisons. -/
instance [HasFiniteOffsets α] (x : α) : Decidable (PairwiseDisjoint x) :=
  decidable_of_iff (∀ s ∈ (toSorted x).spans, ∀ t ∈ (toSorted x).spans,
    s ≠ t → Disjoint (bytes s) (bytes t)) (by
      rw [pairwiseDisjoint_iff, ← offsets_toSorted x]
      rfl)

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
  SortedDisjoint.ofDisjoint xs (partition_of_check h).disjoint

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
