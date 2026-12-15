module

public import Silmaril.Formats.Feather.V2.FixedSizeListInt32.Defs
import Silmaril.Formats.Arrow.Body.Thms
import all Silmaril.Proofs.Formats.Feather.V2.ListInt32.Rows

namespace Silmaril.Proofs.Formats.Feather.V2.FixedSizeListInt32

open Silmaril.Formats.Arrow hiding Field readRows
open Silmaril.Formats.Arrow.ListInt32 hiding Field
open Silmaril.Formats.Feather.V2.FixedSizeListInt32

variable {width : Nat} {bits body : KBytes} {l : Layout} {rows : List Stream.Row}

private theorem select_iff (xs : List (Option Int32)) (i : Nat) (row : Stream.Row) :
    select width bits xs.toArray i = .ok row ↔ Slot width bits xs i row := by
  cases bit : Body.validAt bits i <;> simp [select, Slot, bit, eq_comm]

private theorem ordered (xs : List (Option Int32)) (is : List Nat) :
    is.mapM (select width bits xs.toArray) = .ok rows ↔ List.Forall₂ (Slot width bits xs) is rows := by
  induction is generalizing rows with
  | nil => cases rows <;> simp [pure, Except.pure]
  | cons i is ih =>
    rw [List.mapM_cons]
    constructor
    · intro h
      cases first : select width bits xs.toArray i with
      | error e => simp [first, bind, Except.bind] at h
      | ok x =>
        cases rest : is.mapM (select width bits xs.toArray) with
        | error e => simp [first, rest, bind, Except.bind] at h
        | ok tail =>
          simp only [first, rest, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
          subst rows
          exact .cons ((select_iff ..).mp first) (ih.mp rest)
    · intro h
      cases h with
      | cons head tail => rw [(select_iff ..).mpr head, ih.mpr tail]; rfl

public theorem rows_iff : readRows width l body = .ok rows ↔ RowsAt width l body rows := by
  constructor
  · intro h
    unfold readRows at h
    split at h <;> try contradiction
    rename_i fit
    obtain ⟨size, count, bounds⟩ := not_not.mp fit
    dsimp only at h
    split at h <;> try contradiction
    rename_i bitmap
    cases col : Body.readColumn l.child (l.childBuffers body) with
    | error e => simp [col, Except.mapError, bind, Except.bind] at h
    | ok xs =>
      simp only [col, Except.mapError, bind, Except.bind] at h
      cases slots : (List.range l.parent.length).mapM
          (select width (Body.sliceBuffer body l.parentValidity) (xs.map Stream.int32Slot).toArray) with
      | error e => simp [slots] at h
      | ok rs =>
        simp only [slots] at h
        split at h <;> try contradiction
        rename_i nulls
        cases Except.ok.inj h
        exact ⟨size, count, bounds, not_not.mp bitmap, not_not.mp nulls, xs,
          (Body.readColumn_iff ..).mp col, (ordered ..).mp slots⟩
  · rintro ⟨width, count, fit, bitmap, nulls, xs, col, slots⟩
    simp [readRows, width, count, fit, bitmap, (Body.readColumn_iff ..).mpr col, (ordered ..).mpr slots,
      nulls, Except.mapError, bind, Except.bind, pure, Except.pure]

public theorem spans (w : RowsAt width l body rows) :
    let data := Body.sliceBuffer body l.childValues
    rows.length = l.parent.length ∧ l.child.length = rows.length * width ∧
    4 * l.child.length ≤ data.len ∧
    ∃ xs : List (Option Int32), xs.length = l.child.length ∧
      List.Forall₂ (fun i x => ∃ valid word,
        Body.validAt (Body.sliceBuffer body l.childValidity) i = some valid ∧
        data.readLE (4 * i) 4 = some word ∧ x = if valid then some (Int32.ofNat word) else none)
        (List.range l.child.length) xs ∧
      List.Forall₂ (Slot width (Body.sliceBuffer body l.parentValidity) xs) (List.range rows.length) rows ∧
      ∀ i < rows.length, (xs.extract (i * width) ((i + 1) * width)).length = width := by
  obtain ⟨_, count, _, _, _, physical, col, parents⟩ := w
  have height : rows.length = l.parent.length := by simpa using parents.length_eq.symm
  have children := ListInt32.child_slots col.2.2.1
  have len : (physical.map Stream.int32Slot).length = l.child.length := by
    simpa only [List.length_range] using children.length_eq.symm
  rw [height]
  refine ⟨rfl, count, col.2.1, physical.map Stream.int32Slot, len, children, parents, ?_⟩
  intro i hi
  have bound := Nat.mul_le_mul_right width hi
  simp only [List.extract, List.length_take, List.length_drop, len, count, Nat.add_mul, Nat.one_mul]
  rw [Nat.succ_mul] at bound
  omega

public theorem parent_slot (w : RowsAt width l body rows) (i : Fin rows.length) :
    (rows[i] = none ↔ Body.validAt (Body.sliceBuffer body l.parentValidity) i.val = some false) ∧
    ∀ xs, rows[i] = some xs → xs.length = width := by
  obtain ⟨_, _, _, xs, _, _, slots, size⟩ := spans w
  have point := slots.get (i := i.val) (by simp) i.isLt
  have atIndex : Slot width (Body.sliceBuffer body l.parentValidity) xs i.val rows[i] := by
    simpa using point
  obtain ⟨valid, bit, value⟩ := atIndex
  cases valid <;> simp [bit, value, size _ i.isLt]

end Silmaril.Proofs.Formats.Feather.V2.FixedSizeListInt32
