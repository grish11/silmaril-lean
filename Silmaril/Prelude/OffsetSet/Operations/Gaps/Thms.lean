module

public import Silmaril.Prelude.OffsetSet.Operations.Gaps.Defs
import Silmaril.Proofs.Prelude.OffsetSet.Operations.Gaps

/-! Positive complement runs of an anchored disjoint layout. Filling preserves
the entire original span set, including markers inside occupied fields and gaps. -/

@[expose] public section

namespace Silmaril.OffsetSet.Operations

instance {α : Type*} [HasFiniteOffsets α] (x : α) (lo hi : Nat) : Decidable (Fits x lo hi) :=
  decidable_of_iff (lo ≤ hi ∧ ∀ s ∈ (toSorted x).spans, lo ≤ s.start ∧ s.stop ≤ hi)
    (by simp only [fits_iff, HasFiniteOffsets.spec])

variable (x : SortedDisjoint) (lo hi : Nat) (h : Fits x lo hi)
include h

theorem gapRows_spec :
    let gs := gapRows x.layout.spans lo hi
    gs.Pairwise lt ∧ Positive gs ∧ PairwiseDisjoint gs ∧
      covered gs = Set.Ico lo hi \ covered x :=
  Proofs.Prelude.OffsetSet.Operations.gapRows_spec x lo hi h

/-- A single scan in field order, with no sorting or byte enumeration. -/
def gaps : SortedDisjoint :=
  let spec := gapRows_spec x lo hi h
  ⟨⟨gapRows x.layout.spans lo hi, spec.1⟩, spec.2.2.1.congr rfl⟩

theorem positive_gaps : Positive (gaps x lo hi h) :=
  (gapRows_spec x lo hi h).2.1.congr rfl

theorem covered_gaps : covered (gaps x lo hi h) = Set.Ico lo hi \ covered x :=
  (gapRows_spec x lo hi h).2.2.2

theorem fits_gaps : Fits (gaps x lo hi h) lo hi :=
  BytesWithin.fits ⟨h.valid, by rw [covered_gaps]; exact Set.sdiff_subset⟩
    (positive_gaps x lo hi h)

theorem disjoint_gaps : Disjoint (covered x) (covered (gaps x lo hi h)) := by
  rw [covered_gaps]
  exact Set.disjoint_sdiff_right

/-- Overlay the gap runs and all original rows in canonical order. -/
def fillGaps : SortedDisjoint :=
  unionDisjoint x (gaps x lo hi h) (compatible_of_disjoint _ _ (disjoint_gaps x lo hi h))

theorem offsets_fillGaps : offsets (fillGaps x lo hi h) = offsets x ∪ offsets (gaps x lo hi h) :=
  offsets_unionDisjoint ..

theorem subset_fillGaps : offsets x ⊆ offsets (fillGaps x lo hi h) := by
  rw [offsets_fillGaps]
  exact Set.subset_union_left

theorem disjoint_offsets_gaps : Disjoint (offsets x) (offsets (gaps x lo hi h)) := by
  refine Set.disjoint_left.mpr fun s a b => ?_
  have i : s.start ∈ bytes s := ⟨le_rfl, Nat.lt_add_of_pos_right ((positive_gaps x lo hi h).pos s b)⟩
  exact Set.disjoint_left.mp (disjoint_gaps x lo hi h) ⟨s, a, i⟩ ⟨s, b, i⟩

/-- Removing the original rows recovers exactly the added padding. -/
theorem fillGaps_sdiff : offsets (fillGaps x lo hi h) \ offsets x = offsets (gaps x lo hi h) := by
  rw [offsets_fillGaps]
  exact Set.ext fun _ => ⟨fun a => a.1.resolve_left a.2,
    fun b => ⟨Or.inr b, fun a => Set.disjoint_left.mp (disjoint_offsets_gaps x lo hi h) a b⟩⟩

theorem fits_fillGaps : Fits (fillGaps x lo hi h) lo hi :=
  (fits_union x _ h (fits_gaps x lo hi h)).congr (offsets_fillGaps x lo hi h).symm

theorem covered_fillGaps : covered (fillGaps x lo hi h) = Set.Ico lo hi := by
  rw [covered_congr (y := union x (gaps x lo hi h)) (offsets_fillGaps x lo hi h),
    covered_union, covered_gaps]
  exact Set.union_sdiff_cancel h.bytesWithin.subset

theorem partition_fillGaps : Partition (fillGaps x lo hi h) lo hi :=
  partition_iff.mpr ⟨exactCover_iff.mpr ⟨h.valid, covered_fillGaps x lo hi h⟩, inferInstance⟩

theorem offsets_gaps_of_covers (c : Covers x lo hi) : offsets (gaps x lo hi h) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun s hs => ?_
  have a : s.start ∈ covered (gaps x lo hi h) :=
    ⟨s, hs, le_rfl, Nat.lt_add_of_pos_right ((positive_gaps x lo hi h).pos s hs)⟩
  rw [covered_gaps] at a; exact a.2 (c.covers a.1)

theorem fillGaps_of_covers (c : Covers x lo hi) : fillGaps x lo hi h = x := by
  apply SortedDisjoint.ext
  rw [offsets_fillGaps, offsets_gaps_of_covers x lo hi h c, Set.union_empty]

end Silmaril.OffsetSet.Operations
