module

import Silmaril.Prelude.OffsetSet.Map.Thms
meta import Silmaril.Prelude.OffsetSet.Map.Thms

/-! Distinctions between layout predicates, canonicalization and executable certificates. -/

namespace Silmaril.OffsetSet

-- Strict start bounds allow a positive field to overrun the range.
private theorem overrun : OffsetsWithinUpTo [Span.mk 0 2] 1 ∧
    ¬ BytesWithinUpTo [Span.mk 0 2] 1 := by
  refine ⟨⟨by decide, by simp⟩, fun h => ?_⟩
  have := h.subset (show 1 ∈ covered [Span.mk 0 2] from
    ⟨⟨0, 2⟩, by simp, by simp [bytes, Span.stop]⟩)
  simp at this

-- Byte coverage, even a partition, ignores an out-of-bounds marker.
private theorem outsideMarker : Partition [Span.mk 1 2, ⟨7, 0⟩] 1 3 ∧
    ¬ StartsWithin [Span.mk 1 2, ⟨7, 0⟩] 1 3 := by
  refine ⟨partition_of_contiguous (by decide), fun h => ?_⟩
  have := h.bounds ⟨7, 0⟩ (by simp)
  simp at this

-- A marker at the exclusive end fits but does not have a half-open offset.
private theorem endMarker : Fits [Span.mk 1 2, ⟨3, 0⟩] 1 3 ∧
    ¬ OffsetsWithin [Span.mk 1 2, ⟨3, 0⟩] 1 3 := by
  refine ⟨fits_of_check (by decide), fun h => ?_⟩
  have := h.bounds ⟨3, 0⟩ (by simp)
  simp at this

-- No one field covers the union.
private theorem splitCover : PartitionUpTo [Span.mk 0 1, ⟨1, 1⟩] 2 ∧
    ¬ CoversByOneUpTo [Span.mk 0 1, ⟨1, 1⟩] 2 := by
  refine ⟨partition_of_check (by decide), fun h => ?_⟩
  obtain ⟨s, hs, inc⟩ := h.witness
  have := inc (show 0 ∈ Set.Ico 0 2 by simp)
  have := inc (show 1 ∈ Set.Ico 0 2 by simp)
  simp only [mem_offsets_list, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> simp_all [bytes, Span.stop]

-- The full field plus an interior marker partitions and covers by one, but is not a singleton.
private theorem extraMarker : PartitionUpTo [Span.mk 0 2, ⟨1, 0⟩] 2 ∧
    CoversByOneUpTo [Span.mk 0 2, ⟨1, 0⟩] 2 ∧ ¬ SingletonUpTo [Span.mk 0 2, ⟨1, 0⟩] 2 := by
  refine ⟨partition_of_check (by decide), ⟨by decide, ⟨0, 2⟩, by simp, by rfl⟩, fun h => ?_⟩
  have hm : Span.mk 1 0 ∈ offsets [Span.mk 0 2, ⟨1, 0⟩] := by simp
  rw [h.eq_singleton] at hm
  simp at hm

-- Exact coverage alone permits overlapping fields.
private theorem overlap : ExactCoverUpTo [Span.mk 0 2, ⟨0, 1⟩] 2 ∧
    ¬ PairwiseDisjoint [Span.mk 0 2, ⟨0, 1⟩] := by
  have b : FitsUpTo [Span.mk 0 2, ⟨0, 1⟩] 2 := fitsUpTo_iff.mpr (by simp [Span.Fits, Span.stop])
  have c : CoversByOneUpTo [Span.mk 0 2, ⟨0, 1⟩] 2 := ⟨by decide, ⟨0, 2⟩, by simp, by rfl⟩
  refine ⟨{ toBytesWithin := b.bytesWithin, covers := c.covers.covers }, fun h => ?_⟩
  have := h.unique (s := ⟨0, 2⟩) (t := ⟨0, 1⟩) (i := 0)
    (by simp) (by simp) (by simp [bytes, Span.stop]) (by simp [bytes, Span.stop])
  simp at this

-- Byte disjointness alone does not imply right uniqueness.
private theorem sharedStart : PartitionUpTo [Span.mk 0 0, ⟨0, 2⟩] 2 ∧
    ¬ RightUnique [Span.mk 0 0, ⟨0, 2⟩] := by
  refine ⟨partition_of_check (by decide), fun h => ?_⟩
  have := h.unique (s := ⟨0, 0⟩) (t := ⟨0, 2⟩) (by simp) (by simp) rfl
  simp at this

private theorem emptyLayout : Partition ([] : List Span) 5 5 ∧ ¬ CoversByOne ([] : List Span) 5 5 :=
  ⟨partition_of_check (by decide), fun h => by simpa using h.witness⟩

private theorem emptySingleton : Singleton [Span.mk 5 0] 5 5 := ⟨by decide, by ext; simp⟩

private theorem reversedBounds : ¬ Covers ([] : List Span) 6 5 := fun h => by have := h.valid; omega

private theorem rejectReversed : checkPartition [] 6 5 = false := by decide
private theorem rejectOutside : checkPartition [⟨1, 2⟩, ⟨7, 0⟩] 1 3 = false := by decide
private theorem rejectGap : checkPartition [⟨0, 2⟩, ⟨3, 1⟩] 0 4 = false := by decide
private theorem rejectOverlap : checkPartition [⟨0, 2⟩, ⟨1, 2⟩] 0 3 = false := by decide

-- A huge interval takes two cursor advances.
private theorem largePartition : PartitionUpTo [Span.mk 0 (2^64), ⟨2^64, 1⟩] (2^64 + 1) :=
  partition_of_check (by decide)

-- Equal starts are ordered by length. Only identical pairs collapse.
private theorem pairOrder : (toSorted [(4, 1), (2, 3), (2, 1), (2, 3), (2, 0)]).spans =
    [⟨2, 0⟩, ⟨2, 1⟩, ⟨2, 3⟩, ⟨4, 1⟩] := by
  apply spans_eq_of_sorted (by decide)
  ext ⟨i, n⟩
  simp [Span.toPair, or_assoc, or_comm, or_left_comm]

#guard (toSorted [(4, 1), (2, 3), (2, 1), (2, 3), (2, 0)]).spans.map Span.toPair ==
  [(2, 0), (2, 1), (2, 3), (4, 1)]

private theorem partialZero : Span.mk 5 0 ∈ offsets (Finmap.singleton 5 0 : PartialMap) := by
  simp [Finmap.lookup_singleton_eq]

private theorem finsuppZero (f : Nat →₀ Nat) : Span.mk 5 0 ∉ offsets f := by simp

#guard (partialMapEquiv (Finmap.singleton 5 0)).val.spans.map Span.toPair == [(5, 0)]
#guard (finsuppEquiv (PartialMap.toFinsupp (Finmap.singleton 5 0))).val.spans.isEmpty

private def sparse : Sorted := ⟨[⟨1, 3⟩, ⟨2, 0⟩, ⟨8, 1⟩], by decide⟩

private theorem sparse_disjoint : PairwiseDisjoint sparse := by decide

private def anchored : SortedDisjoint :=
  SortedDisjoint.ofCheck [⟨2, 5⟩, ⟨4, 0⟩, ⟨7, 0⟩] 2 7 (by decide)

-- Prop classes attach to carrier values, and the finite refinement supplies disjointness.
private theorem inferredDisjoint : PairwiseDisjoint anchored := inferInstance

private theorem inferredCoverage {α : Type} [HasOffsets α] (x : α) (lo hi : Nat)
    [Partition x lo hi] : Covers x lo hi := inferInstance

end Silmaril.OffsetSet
