module

import Silmaril.Prelude.OffsetSet.Placement.Indexed.Thms
meta import Silmaril.Prelude.OffsetSet.Placement.Indexed.Defs

/-! # Using the field placement calculator

Import `Placement.Defs` for arithmetic and ordered rows. Import `Placement.Thms`
for proofs and unlabelled sets, or `Placement.Indexed.Thms` for lossless named
sets. Run this guide with
`lake build --wfail +Silmaril.Prelude.OffsetSet.Placement.Examples`.
-/

namespace Silmaril.OffsetSet.Placement

/-! ## Checked input

Each pair specifies a size followed by a positive alignment. One allows every
offset. Zero is rejected even on an empty field. Output spans record a start
and a length. Indices count fields from zero, including empty fields.
-/

#guard (place? [(3, 1), (0, 4), (1, 4)]).map (List.map Row.span) ==
  some [⟨0, 3⟩, ⟨4, 0⟩, ⟨4, 1⟩]
#guard (place? [(8, 8), (0, 0)]).isNone
#guard (indexed? [(3, 0)]).isNone
#guard (indexed? [(0, 1), (0, 1)]).isSome
#guard (dense [0, 0, 2]).map Row.index == [0, 1, 2]
#guard alignment [] == 1 && endOffset [] true == 0 && padding [] true == []

/-! ## Interior and terminal gaps

Alignments 4 and 6 require a common multiple of 12. After the last field
the cursor is at byte 8. Tail rounding adds the interval from 8 up to 12.
Filling keeps the second field at 6. Compaction moves it to 3.
-/

private meta def sample : List Field := [⟨3, 4, by decide⟩, ⟨2, 6, by decide⟩]

#guard alignment sample == 12
#guard extent sample == 8 && endOffset sample true == 12
#guard spans sample == [⟨0, 3⟩, ⟨6, 2⟩]
#guard padding sample false == [⟨3, 3⟩]
#guard padding sample true == [⟨3, 3⟩, ⟨8, 4⟩]
#guard filled sample true == [⟨0, 3⟩, ⟨3, 3⟩, ⟨6, 2⟩, ⟨8, 4⟩]
#guard (compact sample).map Row.span == [⟨0, 3⟩, ⟨3, 2⟩]
#guard (toSorted (indexed sample)).spans == spans sample
#guard (pieces sample true).filterMap Sum.getLeft? == place sample
#guard (pieces sample true).filterMap Sum.getRight? == padding sample true

-- An empty marker may split a hole. It still has its own row and alignment.
#guard padding [Field.packed 1, ⟨0, 4, by decide⟩, ⟨8, 8, by decide⟩] true ==
  [⟨1, 3⟩, ⟨4, 4⟩]
#guard (placeLabelled [("x", Field.packed 0), ("x", Field.packed 0)]).map
  (fun p => (p.1, p.2.index)) == [("x", 0), ("x", 1)]

/-! ## Consuming the certificates

`filledLayout` is a canonical disjoint set with every byte accounted for.
Use `pieces` when field identities and padding tags must survive filling.
-/

example (fs : List Field) (t : Bool) :
    Partition (filledLayout fs t) 0 (endOffset fs t) ∧
      Fits (filledLayout fs t) 0 (endOffset fs t) :=
  ⟨filledLayout_partition fs t, filledLayout_fits fs t⟩

example (fs : List Field) (t : Bool) :
    ((pieces fs t).filterMap Sum.getLeft?).map Row.field = fs := by simp

-- Repack the sizes from tagged entries without moving a field, marker or gap.
example (fs : List Field) (t : Bool) :
    (dense ((pieces fs t).map (fun p => p.span.length))).map Row.span = filled fs t := by
  simpa only [filled, List.map_map, Function.comp_def] using dense_filled fs t

example (fs : List Field) : toDisjoint (indexed fs) = layout fs := indexed_toDisjoint fs

-- Dropping the alignment tag or the index can lose information.
example : indexed [Field.packed 1] ≠ indexed [⟨1, 2, by decide⟩] :=
  fun h => (by decide : [Field.packed 1] ≠ [⟨1, 2, by decide⟩]) (indexed_injective h)

example : denseIndexed [0] ≠ denseIndexed [0, 0] :=
  fun h => (by decide : [0] ≠ [0, 0]) (denseIndexed_injective h)

example : denseLayout [0] = denseLayout [0, 0] := denseLayout_empty_collision

end Silmaril.OffsetSet.Placement
