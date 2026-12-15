module

public import Silmaril.Formats.Feather.V2.DenseUnionInt32.Defs
import Silmaril.Formats.Arrow.Body.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.DenseUnionInt32

open Silmaril.Formats.Arrow hiding Field readRows Row
open Silmaril.Formats.Arrow.ListInt32 hiding Field
open Silmaril.Formats.Feather.V2.DenseUnionInt32

variable {f : Field} {ids offsets body : KBytes} {l : Layout} {rows : List Row}

public theorem select_iff (valid : f.Valid) (xs ys : List (Option Int32)) (i : Nat) (r : Row) :
    select f ids offsets xs.toArray ys.toArray i = .ok r ↔ Slot f ids offsets xs ys i r := by
  constructor
  · intro h
    unfold select at h
    cases tag : ids.readLE i 1 with
    | none => simp [tag] at h
    | some code =>
      cases off : Body.offsetAt offsets i with
      | none => simp [tag, off] at h
      | some j =>
        obtain ⟨raw, bound⟩ := (Body.offsetAt_iff ..).mp off
        simp only [tag, off, List.getElem?_toArray] at h
        by_cases left : code = f.leftId
        · cases atSlot : xs[j]? <;> simp [left, atSlot, pure, Except.pure] at h
          subst r
          exact ⟨tag.trans (congrArg some left), raw, bound, atSlot⟩
        · by_cases right : code = f.rightId
          · cases atSlot : ys[j]? <;> simp [right, valid.2.2.symm, atSlot, pure, Except.pure] at h
            subst r
            exact ⟨tag.trans (congrArg some right), raw, bound, atSlot⟩
          · simp [left, right] at h
  · rintro ⟨tag, raw, bound, atSlot⟩
    have off := (Body.offsetAt_iff ..).mpr ⟨raw, bound⟩
    cases r with
    | mk arm j x =>
      cases arm <;>
        simp [select, tag, off, Field.code, atSlot, valid.2.2.symm, pure, Except.pure]

private theorem ordered {α : Type} {read : Nat → Except Stream.BatchError α} {wire : Nat → α → Prop}
    (point : ∀ i x, read i = .ok x ↔ wire i x) (is : List Nat) (out : List α) :
    is.mapM read = .ok out ↔ List.Forall₂ wire is out := by
  induction is generalizing out with
  | nil => cases out <;> simp [pure, Except.pure]
  | cons i is ih =>
    rw [List.mapM_cons]
    constructor
    · intro h
      cases first : read i with
      | error e => simp [first, bind, Except.bind] at h
      | ok x =>
        cases rest : is.mapM read with
        | error e => simp [first, rest, bind, Except.bind] at h
        | ok tail =>
          simp only [first, rest, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
          subst out
          exact .cons ((point ..).mp first) ((ih tail).mp rest)
    · intro h
      cases h with
      | cons head tail => rw [(point ..).mpr head, (ih _).mpr tail]; rfl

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
        cases slots : (List.range l.parent.length).mapM
            (select f (Body.sliceBuffer body l.ids) (Body.sliceBuffer body l.offsets)
              (xs.map Stream.int32Slot).toArray (ys.map Stream.int32Slot).toArray) with
        | error e => simp [slots] at h
        | ok rs =>
          simp only [slots] at h
          split at h <;> try contradiction
          rename_i order
          cases Except.ok.inj h
          exact ⟨valid, fit, not_not.mp order, xs, ys, (Body.readColumn_iff ..).mp left,
            (Body.readColumn_iff ..).mp right, (ordered (select_iff valid _ _) ..).mp slots⟩
  · rintro ⟨valid, fit, order, xs, ys, left, right, slots⟩
    simp [readRows, valid, fit, order, (Body.readColumn_iff ..).mpr left, (Body.readColumn_iff ..).mpr right,
      (ordered (select_iff valid _ _) ..).mpr slots, Except.mapError, bind, Except.bind, pure, Except.pure]

public theorem spans (w : RowsAt f l body rows) :
    rows.length = l.parent.length ∧ l.parent.nullCount = 0 ∧
      4 * l.left.length ≤ (Body.sliceBuffer body l.leftData).len ∧
      4 * l.right.length ≤ (Body.sliceBuffer body l.rightData).len := by
  obtain ⟨_, fit, _, _, _, left, right, slots⟩ := w
  exact ⟨by simpa using slots.length_eq.symm, fit.2.1, left.2.1, right.2.1⟩

private theorem cells {bits data : KBytes} {is : List Nat} {xs : Column}
    (w : Body.CellsWire (.int32 bits data) is xs) :
    List.Forall₂ (fun i v => Body.CellWire (.int32 bits data) i (v.map Value.int32))
      is (xs.map Stream.int32Slot) := by
  induction is generalizing xs with
  | nil => cases xs <;> simp_all [Body.CellsWire]
  | cons i is ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨⟨bit, valid, word, raw, rfl⟩, rest⟩ := w
      refine .cons ?_ (ih rest)
      exact ⟨bit, valid, word, raw, by cases bit <;> rfl⟩

private theorem chosen {bits data : KBytes} {n : FieldNode} {xs : Column}
    (col : Body.ColumnWire n (.int32 bits data) xs) {j : Nat} {v : Option Int32}
    (atSlot : (xs.map Stream.int32Slot)[j]? = some v) :
    j < n.length ∧ Body.CellWire (.int32 bits data) j (v.map Value.int32) := by
  have g := cells col.2.2.1
  obtain ⟨hi, eq⟩ := List.getElem?_eq_some_iff.mp atSlot
  have hj : j < (List.range n.length).length := by rw [g.length_eq]; exact hi
  exact ⟨by simpa using hj, by simpa only [List.get_eq_getElem, List.getElem_range, eq] using g.get hj hi⟩

public theorem selected (w : RowsAt f l body rows) {i : Nat} {r : Row} (pos : rows[i]? = some r) :
    (Body.sliceBuffer body l.ids).readLE i 1 = some (f.code r.arm) ∧
    (Body.sliceBuffer body l.offsets).readLE (4 * i) 4 = some r.offset ∧ r.offset < 2^31 ∧
    r.offset < (match r.arm with | .left => l.left | .right => l.right).length ∧
    Body.CellWire (l.child body r.arm) r.offset (r.value.map Value.int32) := by
  obtain ⟨_, _, _, _, _, left, right, slots⟩ := w
  obtain ⟨hi, eq⟩ := List.getElem?_eq_some_iff.mp pos
  have slot := slots.get (by rw [slots.length_eq]; exact hi) hi
  simp only [List.get_eq_getElem, List.getElem_range, eq] at slot
  obtain ⟨tag, off, bound, lookup⟩ := slot
  refine ⟨tag, off, bound, ?_⟩
  cases r with
  | mk arm j v =>
    cases arm with
    | left => exact chosen left lookup
    | right => exact chosen right lookup

end Silmaril.Proofs.Formats.Feather.V2.DenseUnionInt32
