module

public import Silmaril.Prelude.LocatedLayout.Thms
public import Silmaril.Prelude.CLayout.Thms
import Silmaril.Proofs.Prelude.LocatedLayout.CLayout

/-! # Resolved C records at aligned bases -/

@[expose] public section
namespace Silmaril.LocatedLayout

open OffsetSet
variable {n : Nat}

/-- The set projection can coalesce identical spans. The record retains all member indices. -/
instance : HasFiniteOffsets (CLayout.Layout n) where
  offsets l := offsets (l.rows.map Placement.Row.span)
  toSorted l := toSorted (l.rows.map Placement.Row.span)
  spec l := HasFiniteOffsets.spec (l.rows.map Placement.Row.span)

instance : BoundedOffsets (CLayout.Layout n) :=
  ⟨fun l => (Proofs.Prelude.LocatedLayout.rows_fit l).congr rfl⟩

/-- Packing may reduce a member's effective alignment to one. -/
def Based.member (x : Based (CLayout.Layout n)) (i : Fin n) : LocatedLayout :=
  ⟨x.relative.member i, ⟨x.base.val + x.relative.offset i,
    Nat.dvd_add (Nat.dvd_trans (x.relative.member_dvd i) x.base.property)
      (x.relative.offset_aligned i)⟩⟩

theorem Based.member_within (x : Based (CLayout.Layout n)) (i : Fin n) :
    (x.member i).span.Within (origin x).span :=
  ⟨Nat.le_add_right _ _, (Nat.add_assoc _ _ _).le.trans (Nat.add_le_add_left (x.relative.bound i) _)⟩

end Silmaril.LocatedLayout
