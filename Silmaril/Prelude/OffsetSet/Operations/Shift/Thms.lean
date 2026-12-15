module

public import Silmaril.Prelude.OffsetSet.Operations.Shift.Defs
import Silmaril.Proofs.Prelude.OffsetSet.Operations.Shift

/-! Translation laws apply to any two carriers with the indicated span sets. -/

@[expose] public section

namespace Silmaril.OffsetSet.Operations

variable {α β : Type*}

@[simp] theorem shift_zero [HasOffsets α] (x : α) : shift 0 x = offsets x := by
  unfold shift
  rw [show shiftSpan 0 = id from funext shiftSpan_zero, Set.image_id]

theorem shift_add [HasOffsets α] (a b : Nat) (x : α) :
    shift a (shift b x) = shift (a + b) x := by
  change shiftSpan a '' (shiftSpan b '' offsets x) = _
  simp only [Set.image_image, shiftSpan_add, shift]

theorem shift_eq_iff [HasOffsets α] [HasOffsets β] (d : Nat) (x : α) (y : β) :
    shift d x = shift d y ↔ offsets x = offsets y :=
  (Set.image_injective.mpr (shiftSpan_injective d)).eq_iff

theorem shift_injective (d : Nat) : Function.Injective (shift (α := Set Span) d) :=
  Set.image_injective.mpr (shiftSpan_injective d)

theorem bytes_shiftSpan (d : Nat) (s : Span) :
    bytes (shiftSpan d s) = (d + ·) '' bytes s :=
  Proofs.Prelude.OffsetSet.Operations.bytes_shiftSpan d s

section Transport

variable [HasOffsets α] [HasOffsets β] {x : α} {y : β} {d lo hi : Nat}
  (e : offsets y = shift d x)
include e

theorem covered_shift : covered y = (d + ·) '' covered x :=
  Proofs.Prelude.OffsetSet.Operations.covered_shift e

theorem disjoint_shift_iff : PairwiseDisjoint y ↔ PairwiseDisjoint x :=
  Proofs.Prelude.OffsetSet.Operations.disjoint_shift_iff e

theorem coversByOne_shift_iff : CoversByOne y (d + lo) (d + hi) ↔ CoversByOne x lo hi :=
  Proofs.Prelude.OffsetSet.Operations.coversByOne_shift_iff e

theorem singleton_shift_iff : Singleton y (d + lo) (d + hi) ↔ Singleton x lo hi :=
  Proofs.Prelude.OffsetSet.Operations.singleton_shift_iff e

theorem startsWithin_shift_iff : StartsWithin y (d + lo) (d + hi) ↔ StartsWithin x lo hi :=
  Proofs.Prelude.OffsetSet.Operations.startsWithin_shift_iff e

theorem offsetsWithin_shift_iff : OffsetsWithin y (d + lo) (d + hi) ↔ OffsetsWithin x lo hi :=
  Proofs.Prelude.OffsetSet.Operations.offsetsWithin_shift_iff e

theorem bytesWithin_shift_iff : BytesWithin y (d + lo) (d + hi) ↔ BytesWithin x lo hi :=
  Proofs.Prelude.OffsetSet.Operations.bytesWithin_shift_iff e

theorem covers_shift_iff : Covers y (d + lo) (d + hi) ↔ Covers x lo hi :=
  Proofs.Prelude.OffsetSet.Operations.covers_shift_iff e

theorem fits_shift_iff : Fits y (d + lo) (d + hi) ↔ Fits x lo hi := by
  rw [fits_iff_bytesWithin_startsWithin, fits_iff_bytesWithin_startsWithin,
    bytesWithin_shift_iff e, startsWithin_shift_iff e]

theorem exactCover_shift_iff : ExactCover y (d + lo) (d + hi) ↔ ExactCover x lo hi := by
  have inj : Function.Injective (d + ·) := fun _ _ => Nat.add_left_cancel
  rw [exactCover_iff, exactCover_iff, covered_shift e, Proofs.Prelude.OffsetSet.Operations.ico_shift,
    (Set.image_injective.mpr inj).eq_iff, Nat.add_le_add_iff_left]

theorem partition_shift_iff : Partition y (d + lo) (d + hi) ↔ Partition x lo hi := by
  rw [partition_iff, partition_iff, exactCover_shift_iff e, disjoint_shift_iff e]

end Transport

def shiftDisjoint [HasDisjointOffsets α] (d : Nat) (x : α) : SortedDisjoint :=
  ⟨shiftFinite d x, (disjoint_shift_iff (offsets_shiftFinite d x)).mpr inferInstance⟩

@[simp] theorem offsets_shiftDisjoint [HasDisjointOffsets α] (d : Nat) (x : α) :
    offsets (shiftDisjoint d x) = shift d x := offsets_shiftFinite d x

@[simp] theorem shiftFinite_zero [HasFiniteOffsets α] (x : α) : shiftFinite 0 x = toSorted x :=
  Sorted.ext (by simp)

@[simp] theorem shiftDisjoint_zero [HasDisjointOffsets α] (x : α) :
    shiftDisjoint 0 x = toDisjoint x := SortedDisjoint.ext (by simp)

theorem shiftFinite_add [HasFiniteOffsets α] (a b : Nat) (x : α) :
    shiftFinite a (shiftFinite b x) = shiftFinite (a + b) x := by
  apply Sorted.ext
  rw [offsets_shiftFinite, offsets_shiftFinite, ← shift_add]
  exact (shift_eq_iff ..).mpr (offsets_shiftFinite b x)

theorem shiftDisjoint_add [HasDisjointOffsets α] (a b : Nat) (x : α) :
    shiftDisjoint a (shiftDisjoint b x) = shiftDisjoint (a + b) x := by
  apply SortedDisjoint.ext
  rw [offsets_shiftDisjoint, offsets_shiftDisjoint, ← shift_add]
  exact (shift_eq_iff ..).mpr (offsets_shiftDisjoint b x)

theorem shiftFinite_injective (d : Nat) : Function.Injective (shiftFinite (α := Sorted) d) :=
  fun x y h => Sorted.ext ((shift_eq_iff d x y).mp (by simpa using congrArg offsets h))

theorem shiftDisjoint_injective (d : Nat) :
    Function.Injective (shiftDisjoint (α := SortedDisjoint) d) :=
  fun x y h => SortedDisjoint.ext ((shift_eq_iff d x y).mp (by simpa using congrArg offsets h))

theorem rebase_isSome [HasFiniteOffsets α] (d : Nat) (x : α) :
    (rebase? d x).isSome ↔ ∀ s ∈ offsets x, d ≤ s.start := by
  simp [rebase?, List.all_eq_true, HasFiniteOffsets.spec]

theorem rebase_spec [HasFiniteOffsets α] (d : Nat) (x : α) (y : Sorted) :
    rebase? d x = some y ↔ shift d y = offsets x :=
  Proofs.Prelude.OffsetSet.Operations.rebase_spec d x y

@[simp] theorem rebase_shiftFinite [HasFiniteOffsets α] (d : Nat) (x : α) :
    rebase? d (shiftFinite d x) = some (toSorted x) := by
  rw [rebase_spec, offsets_shiftFinite, shift_eq_iff, offsets_toSorted]

end Silmaril.OffsetSet.Operations
