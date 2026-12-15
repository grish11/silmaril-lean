module

public import Silmaril.Formats.Feather.V2.ListInt32.Defs
import Silmaril.Formats.Arrow.Body.Thms
import Silmaril.Formats.Arrow.ListInt32.Stream.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.ListInt32

open Silmaril.Formats.Arrow hiding Row readRows
open Silmaril.Formats.Arrow.ListInt32.Stream

variable {bitmap offsets : KBytes} {children : Array (Option Int32)}
  {index : Nat} {row : Row}

private theorem row_read (w : RowWire bitmap offsets children index row) :
    readRow bitmap offsets children index = .ok row := by
  obtain ⟨valid, lo, hi, bit, first, last, order, bound, rfl⟩ := w
  simp [readRow, first, last, order, bound, bit, pure, Except.pure]

public theorem row_iff :
    readRow bitmap offsets children index = .ok row ↔
    ∃ (valid : Bool) (lo hi : Nat),
      Body.validAt bitmap index = some valid ∧
      offsets.readLE (4 * index) 4 = some lo ∧ offsets.readLE (4 * (index + 1)) 4 = some hi ∧
      lo ≤ hi ∧ hi < 2^31 ∧ hi ≤ children.size ∧
      row = (if valid then some (children.toList.extract lo hi) else none) := by
  constructor
  · intro h
    obtain ⟨valid, lo, hi, bit, left, right, order, bound, eq⟩ := readRow_wire h
    rw [Body.offsetAt_iff] at left right
    exact ⟨valid, lo, hi, bit, left.1, right.1, order, right.2, bound, eq⟩
  · rintro ⟨valid, lo, hi, bit, left, right, order, signed, bound, eq⟩
    exact row_read ⟨valid, lo, hi, bit, (Body.offsetAt_iff ..).mpr ⟨left, order.trans_lt signed⟩,
      (Body.offsetAt_iff ..).mpr ⟨right, signed⟩, order, bound, eq⟩

private theorem ordered {is : List Nat} {rows : List Row}
    (w : List.Forall₂ (RowWire bitmap offsets children) is rows) :
    is.mapM (readRow bitmap offsets children) = .ok rows := by
  induction w with
  | nil => rfl
  | cons head _ ih => rw [List.mapM_cons, row_read head, ih]; rfl

public theorem rows_iff {layout : Layout} {body : KBytes} {rows : List Row} :
    readRows layout body = .ok rows ↔ RowsWire layout body rows := by
  refine ⟨readRows_wire, ?_⟩
  rintro ⟨fit, bits, size, first, last, nulls, _, physical, _, column, slots⟩
  simp [readRows, fit, bits, size, first, last, (Body.readColumn_iff ..).mpr column,
    ordered slots, nulls, Except.mapError, bind, Except.bind, pure, Except.pure]

private theorem child_slots {data : KBytes} {indices : List Nat} {physical : Column}
    (w : Body.CellsWire (.int32 bitmap data) indices physical) :
    List.Forall₂ (fun i x => ∃ valid word, Body.validAt bitmap i = some valid ∧
      data.readLE (4 * i) 4 = some word ∧ x = if valid then some (Int32.ofNat word) else none)
      indices (physical.map int32Slot) := by
  induction indices generalizing physical with
  | nil => cases physical <;> first | exact .nil | contradiction
  | cons i is ih =>
    cases physical with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨⟨valid, bit, word, bytes, eq⟩, rest⟩ := w
      refine .cons ⟨valid, word, bit, bytes, ?_⟩ (ih rest)
      cases valid <;> simp [eq, int32Slot]

public theorem spans {layout : Layout} {body : KBytes} {rows : List Row}
    (w : RowsWire layout body rows) :
    let data := Body.sliceBuffer body layout.childValues
    4 * layout.child.length ≤ data.len ∧
    ∃ xs : List (Option Int32), xs.length = layout.child.length ∧
      List.Forall₂ (fun i x => ∃ valid word,
        Body.validAt (Body.sliceBuffer body layout.childValidity) i = some valid ∧
        data.readLE (4 * i) 4 = some word ∧ x = if valid then some (Int32.ofNat word) else none)
        (List.range layout.child.length) xs ∧
      List.Forall₂ (RowWire (Body.sliceBuffer body layout.parentValidity)
        (Body.sliceBuffer body layout.offsets) xs.toArray) (List.range layout.parent.length) rows := by
  obtain ⟨_, _, _, _, _, _, _, physical, len, col, parents⟩ := w
  exact ⟨col.2.1, physical.map int32Slot, by simp [len], child_slots col.2.2.1, parents⟩

end Silmaril.Proofs.Formats.Feather.V2.ListInt32
