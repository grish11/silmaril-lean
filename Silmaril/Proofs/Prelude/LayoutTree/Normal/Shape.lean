module

public import Silmaril.Prelude.LayoutTree.Normal.Shape

public section
namespace Silmaril.Proofs.Prelude.LayoutTree
open Silmaril.LayoutTree

theorem walk_isConj {ι : Type} (t : Tree ι) (h : t.ty.structOnly = true) (p : Position) :
    (t.walk p).IsConj := by
  induction t generalizing p with
  | leaf => trivial
  | named _ _ ih => exact ih h _
  | array _ _ ih => exact fun _ => ih h _
  | record k _ _ _ ih =>
    cases k with
    | union => contradiction
    | struct => exact fun i => ih i (of_decide_eq_true h i) _

end Silmaril.Proofs.Prelude.LayoutTree
