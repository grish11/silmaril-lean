module

public import Silmaril.Prelude.OffsetSet.Operations.Named.Defs
import Silmaril.Proofs.Prelude.OffsetSet.Operations.Named

/-! Shifting and gap filling commute with erasure. Padding is tagged with
`none` and original labels survive under `some`, even on empty fields. -/

@[expose] public section

namespace Silmaril.OffsetSet.Operations

variable {L : Type*}

theorem owns_shift (d : Nat) (x : Named.Disjoint L) :
    Named.Owns (shiftRow d '' x.val.members) :=
  Proofs.Prelude.OffsetSet.Operations.owns_shift d x

theorem owns_padding (x : Named.Disjoint L) (g : SortedDisjoint)
    (h : Disjoint (covered x) (covered g)) :
    Named.Owns (withPadding x.val g.layout.spans).members :=
  Proofs.Prelude.OffsetSet.Operations.owns_padding x g h

def shiftNamed (d : Nat) (x : Named.Disjoint L) : Named.Disjoint L :=
  x.map (shiftRow d) (owns_shift d x)

@[simp] theorem rows_shiftNamed (d : Nat) (x : Named.Disjoint L) :
    Named.rows (shiftNamed d x) = shiftRow d '' Named.rows x :=
  Named.Finite.members_map _ _

@[simp] theorem offsets_shiftNamed (d : Nat) (x : Named.Disjoint L) :
    offsets (shiftNamed d x) = shift d x := by
  rw [← Named.erase_rows, rows_shiftNamed, shift, ← Named.erase_rows,
    Named.erase_eq_image, Named.erase_eq_image, Set.image_image, Set.image_image]
  rfl

theorem toDisjoint_shiftNamed (d : Nat) (x : Named.Disjoint L) :
    toDisjoint (shiftNamed d x) = shiftDisjoint d x :=
  SortedDisjoint.ext (by simp)

@[simp] theorem shiftNamed_zero (x : Named.Disjoint L) : shiftNamed 0 x = x := by
  apply Named.Disjoint.ext
  change x.val.map (shiftRow 0) = x.val
  rw [show shiftRow 0 = id from funext fun r => by simp [shiftRow], Named.Finite.map_id]

theorem shiftNamed_add (a b : Nat) (x : Named.Disjoint L) :
    shiftNamed a (shiftNamed b x) = shiftNamed (a + b) x := by
  apply Named.Disjoint.ext
  change (x.val.map _).map _ = x.val.map _
  rw [Named.Finite.map_comp, show shiftRow a ∘ shiftRow b = shiftRow (a + b) from
    funext fun r => by simp [shiftRow]]

theorem shiftRow_injective (d : Nat) : Function.Injective (shiftRow (L := L) d) := by
  rintro ⟨l, s⟩ ⟨k, t⟩
  simp [shiftRow, (shiftSpan_injective d).eq_iff]

theorem shiftNamed_injective (d : Nat) : Function.Injective (shiftNamed (L := L) d) :=
  fun _ _ h => Named.Disjoint.ext
    (Named.Finite.map_injective (shiftRow_injective d) (congrArg Named.Disjoint.val h))

variable (x : Named.Disjoint L) (lo hi : Nat) (h : Fits x lo hi)
include h

/-- Padding depends only on the erased disjoint layout. -/
def padding : SortedDisjoint :=
  gaps (toDisjoint x) lo hi (h.congr (offsets_toDisjoint x).symm)

def fillGapsNamed : Named.Disjoint (Option L) where
  val := withPadding x.val (padding x lo hi h).layout.spans
  owns := owns_padding x (padding x lo hi h)
    (by rw [← covered_congr (offsets_toDisjoint x)]; exact disjoint_gaps ..)

theorem rows_fillGapsNamed :
    Named.rows (fillGapsNamed x lo hi h) =
      Named.relabel some (Named.rows x) ∪ paddingRow '' offsets (padding x lo hi h) :=
  members_withPadding _ _

@[simp] theorem mem_fillGapsNamed_some (l : L) (s : Span) :
    (some l, s) ∈ Named.rows (fillGapsNamed x lo hi h) ↔ (l, s) ∈ Named.rows x := by
  simp [rows_fillGapsNamed, Named.relabel, Named.rowMap, paddingRow, Prod.exists]

@[simp] theorem mem_fillGapsNamed_none (s : Span) :
    (none, s) ∈ Named.rows (fillGapsNamed x lo hi h) ↔ s ∈ offsets (padding x lo hi h) := by
  simp [rows_fillGapsNamed, Named.relabel, Named.rowMap, paddingRow]

theorem offsets_fillGapsNamed :
    offsets (fillGapsNamed x lo hi h) = offsets x ∪ offsets (padding x lo hi h) := by
  ext s
  simp [Named.mem_offsets, Option.exists, or_comm]

theorem toDisjoint_fillGapsNamed :
    toDisjoint (fillGapsNamed x lo hi h) =
      fillGaps (toDisjoint x) lo hi (h.congr (offsets_toDisjoint x).symm) :=
  SortedDisjoint.ext (by simp [offsets_fillGapsNamed, offsets_fillGaps, padding])

theorem partition_fillGapsNamed : Partition (fillGapsNamed x lo hi h) lo hi := by
  apply Partition.congr (y := fillGapsNamed x lo hi h) _ (offsets_toDisjoint _)
  rw [toDisjoint_fillGapsNamed]
  exact partition_fillGaps ..

theorem fits_fillGapsNamed : Fits (fillGapsNamed x lo hi h) lo hi := by
  apply Fits.congr (y := fillGapsNamed x lo hi h) _ (offsets_toDisjoint _)
  rw [toDisjoint_fillGapsNamed]
  exact fits_fillGaps ..

end Silmaril.OffsetSet.Operations
