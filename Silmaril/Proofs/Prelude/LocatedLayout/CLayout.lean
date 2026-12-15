module

public import Silmaril.Prelude.CLayout.Thms
public import Silmaril.Prelude.LocatedLayout.Offsets.Thms

public section
namespace Silmaril.Proofs.Prelude.LocatedLayout

open OffsetSet

theorem rows_fit {n : Nat} (l : CLayout.Layout n) :
    FitsUpTo (l.rows.map Placement.Row.span) l.size := by
  apply fitsUpTo_iff.mpr
  intro s hs
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
  let i : Fin n := ⟨j, by simpa using hj⟩
  change (l.row i).span.start + (l.row i).field.size ≤ l.size
  rw [l.row_field]
  exact l.bound i

end Silmaril.Proofs.Prelude.LocatedLayout
