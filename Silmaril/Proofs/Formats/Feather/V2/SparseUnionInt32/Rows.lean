module

public import Silmaril.Formats.Feather.V2.SparseUnionInt32.Defs
import all Silmaril.Proofs.Formats.Feather.V2.DenseUnionInt32.Rows
import Silmaril.Formats.Arrow.Body.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.SparseUnionInt32

open Silmaril.Formats.Arrow hiding Field readRows Row
open Silmaril.Formats.Arrow.ListInt32 hiding Field
open Silmaril.Formats.Feather.V2.SparseUnionInt32

variable {f : Field} {ids body : KBytes} {l : Layout} {rows : List Row}

public theorem select_iff (valid : f.Valid) (xs ys : List (Option Int32)) (i : Nat) (r : Row) :
    select f ids xs.toArray ys.toArray i = .ok r ↔ Slot f ids xs ys i r := by
  constructor
  · intro h
    unfold select at h
    cases tag : ids.readLE i 1 with
    | none => simp [tag] at h
    | some code =>
      simp only [tag, List.getElem?_toArray] at h
      by_cases left : code = f.leftId
      · cases atSlot : xs[i]? <;> simp [left, atSlot, pure, Except.pure] at h
        subst r
        exact ⟨tag.trans (congrArg some left), atSlot⟩
      · by_cases right : code = f.rightId
        · cases atSlot : ys[i]? <;> simp [right, valid.2.2.symm, atSlot, pure, Except.pure] at h
          subst r
          exact ⟨tag.trans (congrArg some right), atSlot⟩
        · simp [left, right] at h
  · rintro ⟨tag, atSlot⟩
    cases r with
    | mk arm x =>
      cases arm <;> simp [select, tag, Field.code, atSlot, valid.2.2.symm, pure, Except.pure]

public theorem rows_iff : readRows f l body = .ok rows ↔ RowsAt f l body rows := by
  constructor
  · intro h
    unfold readRows at h
    split at h <;> try contradiction
    rename_i fit
    obtain ⟨valid, fit⟩ := not_not.mp fit
    cases left : Body.readColumn l.left (l.child body .left) with
    | error e => simp [left, Except.mapError, bind, Except.bind] at h
    | ok xs =>
      cases right : Body.readColumn l.right (l.child body .right) with
      | error e => simp [left, right, Except.mapError, bind, Except.bind] at h
      | ok ys =>
        simp only [left, right, Except.mapError, bind, Except.bind] at h
        exact ⟨valid, fit, xs, ys, (Body.readColumn_iff ..).mp left, (Body.readColumn_iff ..).mp right,
          (DenseUnionInt32.ordered (select_iff valid _ _) ..).mp h⟩
  · rintro ⟨valid, fit, xs, ys, left, right, slots⟩
    simp [readRows, valid, fit, (Body.readColumn_iff ..).mpr left, (Body.readColumn_iff ..).mpr right,
      (DenseUnionInt32.ordered (select_iff valid _ _) ..).mpr slots, Except.mapError, bind, Except.bind]

public theorem spans (w : RowsAt f l body rows) :
    rows.length = l.parent.length ∧ l.parent.nullCount = 0 ∧
      l.ids.length = rows.length ∧ l.left.length = rows.length ∧ l.right.length = rows.length ∧
      l.childCount = 2 * rows.length ∧
      4 * rows.length ≤ (Body.sliceBuffer body l.leftData).len ∧
      4 * rows.length ≤ (Body.sliceBuffer body l.rightData).len := by
  obtain ⟨_, ⟨_, nulls, size, a, b⟩, _, _, left, right, slots⟩ := w
  have height : rows.length = l.parent.length := by simpa using slots.length_eq.symm
  rw [height]
  refine ⟨rfl, nulls, size, a, b, by unfold Layout.childCount; omega, ?_, ?_⟩
  · rw [← a]; exact left.2.1
  · rw [← b]; exact right.2.1

private theorem stored {bits data : KBytes} {node : FieldNode} {xs : Column}
    (col : Body.ColumnWire node (.int32 bits data) xs) {i : Nat} (hi : i < node.length) :
    ∃ v : Option Int32, Body.CellWire (.int32 bits data) i (v.map Value.int32) := by
  have g := DenseUnionInt32.cells col.2.2.1
  have pos : i < (List.range node.length).length := by simpa using hi
  have cell := g.get pos (pos.trans_eq g.length_eq)
  simp only [List.get_eq_getElem, List.getElem_range] at cell
  exact ⟨_, cell⟩

public theorem physical (w : RowsAt f l body rows) {i : Nat} (hi : i < rows.length) (arm : Arm) :
    ∃ v : Option Int32, Body.CellWire (l.child body arm) i (v.map Value.int32) := by
  obtain ⟨_, _, _, a, b, _⟩ := spans w
  obtain ⟨_, _, _, _, left, right, _⟩ := w
  cases arm with
  | left => exact stored left (hi.trans_eq a.symm)
  | right => exact stored right (hi.trans_eq b.symm)

public theorem selected (w : RowsAt f l body rows) {i : Nat} {r : Row} (pos : rows[i]? = some r) :
    (Body.sliceBuffer body l.ids).readLE i 1 = some (f.code r.arm) ∧
    Body.CellWire (l.child body r.arm) i (r.value.map Value.int32) := by
  obtain ⟨_, _, _, _, left, right, slots⟩ := w
  obtain ⟨hi, eq⟩ := List.getElem?_eq_some_iff.mp pos
  have slot := slots.get (by rw [slots.length_eq]; exact hi) hi
  simp only [List.get_eq_getElem, List.getElem_range, eq] at slot
  obtain ⟨tag, lookup⟩ := slot
  refine ⟨tag, ?_⟩
  cases r with
  | mk arm v =>
    cases arm with
    | left => exact (DenseUnionInt32.chosen left lookup).2
    | right => exact (DenseUnionInt32.chosen right lookup).2

end Silmaril.Proofs.Formats.Feather.V2.SparseUnionInt32
