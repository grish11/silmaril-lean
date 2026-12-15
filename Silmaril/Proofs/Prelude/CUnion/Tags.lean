module

public import Silmaril.Prelude.CUnion.Defs

public section
namespace Silmaril.Proofs.Prelude.CUnion

theorem index_value {κ : Type} [DecidableEq κ] {n : Nat} (t : Silmaril.CUnion.Tags κ n)
    (i : Fin n) : t.index? (t.value i) = some i := by
  unfold Silmaril.CUnion.Tags.index?
  cases e : (List.finRange n).find? (fun j => decide (t.value j = t.value i)) with
  | none => exact False.elim ((List.find?_eq_none.mp e i (by simp)) (by simp))
  | some j =>
    have eq := List.find?_some e
    exact congrArg some (t.injective (of_decide_eq_true eq))

end Silmaril.Proofs.Prelude.CUnion
