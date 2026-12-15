module

public import Silmaril.Prelude.OffsetSet.Placement.Indexed.Defs

public section
namespace Silmaril.Proofs.Prelude.OffsetSet.Placement

open Silmaril.OffsetSet Silmaril.OffsetSet.Placement

/-- Membership determines the entire list when the label recovers the index. -/
theorem labelledRows_eq {L : Type*} (label : Row → L) (key : L → Nat)
    (hk : ∀ r, key (label r) = r.index) {fs gs : List Field}
    (h : withLabels label fs = withLabels label gs) :
    labelledRows label fs = labelledRows label gs := by
  let lt (p q : Named.Row L) := key p.1 < key q.1
  let : Std.Irrefl lt := ⟨fun _ => Nat.lt_irrefl _⟩
  let : Std.Antisymm lt := ⟨fun _ _ a b => (Nat.lt_asymm a b).elim⟩
  have sorted (xs : List Field) : (labelledRows label xs).Pairwise lt := by
    have ord : ((place xs).map Row.index).Pairwise (· < ·) := by
      rw [place_indices]
      exact List.pairwise_lt_range
    simpa only [labelledRows, List.pairwise_map, lt, hk] using ord
  apply (sorted fs).eq_of_mem_iff (sorted gs)
  intro p
  change p ∈ Named.rows (withLabels label fs) ↔ p ∈ Named.rows (withLabels label gs)
  rw [h]

end Silmaril.Proofs.Prelude.OffsetSet.Placement
