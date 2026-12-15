module

public import Silmaril.Formats.Feather.V2.Recursive.Rows.Defs
import Silmaril.Formats.Arrow.RecursiveSchema.Batch.Rows.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.Recursive.Rows

open Silmaril.Formats.Arrow.RecursiveSchema.Batch
open Rows

private theorem cells_unique {ps : List (Semantics.Column × Nat)} {xs ys : Row}
    (h : CellsWire ps xs) (g : CellsWire ps ys) : xs = ys := by
  refine @CellsWire.rec
    (fun c i a _ => ∀ b, CellWire c i b → a = b)
    (fun positions x _ => ∀ y, CellsWire positions y → x = y)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ps xs h ys g
  all_goals intros
  all_goals rename_i other
  all_goals cases other <;> simp_all [Present]
  all_goals grind

public theorem projection_unique {p : Semantics.Observation} {x y : Observation}
    (h : ProjectionWire p x) (g : ProjectionWire p y) : x = y := by
  have count := h.rowCount.trans g.rowCount.symm
  have size := h.positions.length_eq.symm.trans g.positions.length_eq
  have rows : x.rows = y.rows := by
    apply List.ext_getElem size
    intro i a b
    exact cells_unique (h.row_at (List.getElem?_eq_getElem a)) (g.row_at (List.getElem?_eq_getElem b))
  cases x; cases y; simp_all

public theorem project_iff {limits : Limits} {schema : Silmaril.Formats.Arrow.RecursiveSchema.Schema}
    {input : KBytes} {off : Nat} {f : Frame limits schema input off}
    {p : Semantics.Observation} (h : Semantics.ObservationWire f p) (out : Observation) :
    project limits.schema.depth p = .ok out ↔ ProjectionWire p out := by
  refine ⟨project_wire, fun g => ?_⟩
  obtain ⟨x, eq⟩ := project_total h
  exact eq.trans (congrArg Except.ok (projection_unique (project_wire eq) g))

end Silmaril.Proofs.Formats.Feather.V2.Recursive.Rows
