module

public import Silmaril.Prelude.LocatedLayout.Offsets.Defs

public section
namespace Silmaril.Proofs.Prelude.LocatedLayout

open OffsetSet Silmaril.LocatedLayout

theorem minimal_le_iff {T : Type*} [HasFiniteOffsets T] (x : T) (n : Nat) :
    (minimal x).size ≤ n ↔ FitsUpTo x n := by
  have bounds (xs : List Span) :
      ((xs.map Span.stop).foldr max 0 ≤ n) ↔ ∀ s ∈ xs, s.stop ≤ n := by
    induction xs with
    | nil => simp
    | cons s xs ih => simp [ih]
  rw [fitsUpTo_iff]
  simpa only [minimal, Placement.Field.packed, Span.Fits, HasFiniteOffsets.spec] using
    bounds (toSorted x).spans

end Silmaril.Proofs.Prelude.LocatedLayout
