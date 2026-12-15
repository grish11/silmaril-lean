module

import Silmaril.Prelude.OffsetSet.Operations.Named.Thms
meta import Silmaril.Prelude.OffsetSet.Operations.Named.Thms

/-! Executable tests and kernel-checked examples for placed layouts. -/

namespace Silmaril.OffsetSet.Operations

-- The marker at 5 is inside a field. The marker at 9 is inside a gap.
private def placed : Sorted :=
  ⟨[⟨4, 4⟩, ⟨5, 0⟩, ⟨9, 0⟩, ⟨10, 1⟩, ⟨12, 0⟩], by decide⟩

private def layout : SortedDisjoint := ⟨placed, by decide⟩
private theorem bounded : Fits layout 2 12 := by decide
private def packed := fillGaps layout 2 12 bounded

private theorem runs : (gaps layout 2 12 bounded).layout.spans =
    [⟨2, 2⟩, ⟨8, 2⟩, ⟨11, 1⟩] := by decide

private theorem moved : Partition (shiftDisjoint 100 packed) 102 112 :=
  (partition_shift_iff (offsets_shiftDisjoint 100 packed)).mpr (partition_fillGaps ..)

private theorem movedFits : Fits (shiftDisjoint 100 packed) 102 112 :=
  (fits_shift_iff (offsets_shiftDisjoint 100 packed)).mpr (fits_fillGaps ..)

private theorem idempotent : fillGaps packed 2 12 (fits_fillGaps ..) = packed :=
  fillGaps_of_covers _ _ _ _ (partition_fillGaps layout 2 12 bounded).toCovers

#guard packed.layout.spans.map Span.toPair ==
  [(2, 2), (4, 4), (5, 0), (8, 2), (9, 0), (10, 1), (11, 1), (12, 0)]
#guard checkPartition packed.layout.spans 2 12
#guard (rebase? 100 (shiftDisjoint 100 packed)).map (fun x => x.spans.map Span.toPair) ==
  some (packed.layout.spans.map Span.toPair)

private def marker : SortedDisjoint := ⟨⟨[⟨5, 0⟩], by decide⟩, by decide⟩

private theorem huge : (gaps marker 0 (2^64) (by decide)).layout.spans = [⟨0, 2^64⟩] :=
  by decide

private theorem emptyRange : (gaps marker 5 5 (by decide)).layout.spans = [] := by decide
private theorem reversed : ¬ Fits marker 5 4 := by decide
private theorem underflow : rebase? 6 marker = none := by decide

-- A shared byte need not belong to any shared row.
private def left : List Span := [⟨1, 3⟩]
private def right : List Span := [⟨3, 3⟩]

private theorem strictInter : 3 ∈ covered (geometricInter left right) ∧
    3 ∉ covered (inter left right) := by
  constructor
  · rw [covered_geometricInter]
    simp [covered, left, right, bytes, Span.stop]
  · rintro ⟨s, ⟨a, b⟩, _⟩
    simp [left, right] at a b
    grind

#guard (interFinite left right).spans.isEmpty
#guard (geometricInterFinite left right).spans.map Span.toPair == [(3, 1)]
#guard (overlayFinite left right).spans.map Span.toPair == [(1, 3), (3, 3)]
#guard !decide (Compatible left right)
#guard decide (Compatible left left)
#guard (interDisjoint marker marker).layout.spans.map Span.toPair == [(5, 0)]
#guard (geometricInterDisjoint marker marker).layout.spans.isEmpty

-- Repeated positive rows across the two inputs are safe.
private theorem shared : unionDisjoint layout layout (by decide) = layout :=
  SortedDisjoint.ext (by simp [union])

-- The original anonymous marker keeps its own label, distinct from fresh padding.
private def labelledRows : List (Named.Row (Option Nat)) :=
  [(some 1, ⟨4, 4⟩), (none, ⟨5, 0⟩), (some 2, ⟨5, 0⟩)]

private def labelled := Named.Disjoint.ofCheck labelledRows (by decide)

private theorem labelledFits : Fits labelled 2 10 := by
  rw [fits_iff, labelled, Named.offsets_ofCheck]
  simp [labelledRows, Span.stop]

private def filled := fillGapsNamed labelled 2 10 labelledFits

private theorem anonymous : (some none, Span.mk 5 0) ∈ Named.rows filled := by
  simp [filled, labelled, labelledRows, Named.listRows]

private theorem retained : (some (some 2), Span.mk 5 0) ∈ Named.rows filled := by
  simp [filled, labelled, labelledRows, Named.listRows]

private theorem shifted : Partition (shiftNamed 3 filled) 5 13 :=
  (partition_shift_iff (offsets_shiftNamed 3 filled)).mpr (partition_fillGapsNamed ..)

#guard (toSorted (shiftNamed 3 filled)).spans.map Span.toPair ==
  [(5, 2), (7, 4), (8, 0), (11, 2)]

end Silmaril.OffsetSet.Operations
