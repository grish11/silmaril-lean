module

public import Silmaril.Formats.Feather.V2.LargeListViewInt32.Defs
import all Silmaril.Formats.Feather.V2.LargeListViewInt32.Reader.Defs
import all Silmaril.Proofs.Formats.Feather.V2.DenseUnionInt32.Rows
import all Silmaril.Proofs.Formats.Feather.V2.ListViewInt32.Rows
import Silmaril.Formats.Arrow.Body.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.LargeListViewInt32

open Silmaril.Formats.Arrow hiding readRows
open Silmaril.Formats.Arrow.ListInt32
open Silmaril.Formats.Feather.V2.ListViewInt32 (View Decoded Layout logical visible materialized)
open Silmaril.Formats.Feather.V2.LargeListViewInt32

variable {body : KBytes} {l : Layout} {vs : List View} {out : Decoded} {available : Nat}

public theorem wordAt_iff (bytes : KBytes) (i n : Nat) :
    wordAt bytes i = some n ↔ bytes.readLE (8 * i) 8 = some n ∧ n < 2^63 := by
  unfold wordAt
  cases bytes.readLE (8 * i) 8 with
  | none => simp
  | some word =>
    by_cases sign : word < 2^63 <;> simp [sign] <;> rintro rfl <;> omega

public theorem view_iff (bits os sizes : KBytes) (n i : Nat) (v : View) :
    readView bits os sizes n i = .ok v ↔ ViewAt bits os sizes n i v := by
  constructor
  · intro h
    unfold readView at h
    split at h <;> try contradiction
    rename_i start left
    split at h <;> try contradiction
    rename_i size count
    by_cases bound : start + size > n
    · simp only [bound, ↓reduceIte] at h
      contradiction
    simp only [bound, ↓reduceIte] at h
    split at h <;> try contradiction
    rename_i valid bit
    cases Except.ok.inj h
    obtain ⟨a, b⟩ := (wordAt_iff ..).mp left
    obtain ⟨c, d⟩ := (wordAt_iff ..).mp count
    exact ⟨a, b, c, d, by dsimp; omega, Nat.le_of_not_gt bound, bit⟩
  · rintro ⟨a, b, c, d, _, bound, bit⟩
    simp [readView, (wordAt_iff ..).mpr ⟨a, b⟩, (wordAt_iff ..).mpr ⟨c, d⟩,
      Nat.not_lt.mpr bound, bit, pure, Except.pure]

private theorem views_iff : readViews l body = .ok vs ↔ ViewsAt l body vs := by
  unfold ViewsAt
  rw [← DenseUnionInt32.ordered (view_iff _ _ _ _) ..]
  unfold readViews
  by_cases fit : Geometry l body
  · simp only [fit, not_true_eq_false, ↓reduceIte, true_and]
    cases (List.range l.parent.length).mapM (readView (Body.sliceBuffer body l.validity)
      (Body.sliceBuffer body l.offsets) (Body.sliceBuffer body l.sizes) l.child.length) with
    | error e => simp [bind, Except.bind]
    | ok xs =>
      by_cases eq : xs = vs
      · subst xs
        simp [bind, Except.bind, pure, Except.pure]
      · simp [eq, bind, Except.bind, pure, Except.pure]
        split
        · simp [eq]
        · intro h
          contradiction
  · simp [fit]
    intro h
    contradiction

private theorem rows_iff :
    readRows available l body = .ok out ↔
      visible out.views ≤ available ∧ RowsAt l body out := by
  constructor
  · intro h
    unfold readRows at h
    cases rv : readViews l body with
    | error e => simp [rv, bind, Except.bind] at h
    | ok vs =>
      simp only [rv, bind, Except.bind] at h
      split at h <;> try contradiction
      rename_i cap
      cases rc : Body.readColumn l.child (l.column body) with
      | error e => simp [rc, Except.mapError] at h
      | ok xs =>
        simp only [rc, Except.mapError, pure, Except.pure, Except.ok.injEq, ListViewInt32.select_eq] at h
        subst out
        exact ⟨Nat.le_of_not_gt cap, views_iff.mp rv, ⟨xs, (Body.readColumn_iff ..).mp rc, rfl⟩, rfl⟩
  · rintro ⟨cap, rv, ⟨xs, col, children⟩, rows⟩
    simp [readRows, views_iff.mpr rv, Nat.not_lt.mpr cap, (Body.readColumn_iff ..).mpr col,
      ← children, ListViewInt32.select_eq, ← rows, Except.mapError, bind, Except.bind, pure, Except.pure]

public theorem spans (w : RowsAt l body out) :
    out.rows.length = l.parent.length ∧ out.views.length = l.parent.length ∧
    out.children.length = l.child.length ∧
    4 * l.child.length ≤ (Body.sliceBuffer body l.values).len := by
  obtain ⟨⟨_, views, _⟩, ⟨_, col, children⟩, rows⟩ := w
  have count : out.views.length = l.parent.length := by simpa using views.length_eq.symm
  have slots := DenseUnionInt32.cells col.2.2.1
  exact ⟨by simp [rows, count], count, by simpa [children] using slots.length_eq.symm, col.2.1⟩

public theorem child (w : RowsAt l body out) {i : Nat} {x : Option Int32}
    (pos : out.children[i]? = some x) :
    Body.CellWire (l.column body) i (x.map Value.int32) := by
  obtain ⟨_, ⟨_, col, eq⟩, _⟩ := w
  rw [eq] at pos
  exact (DenseUnionInt32.chosen col pos).2

public theorem selected (w : RowsAt l body out) {i : Nat} {v : View}
    (pos : out.views[i]? = some v) :
    ViewAt (Body.sliceBuffer body l.validity) (Body.sliceBuffer body l.offsets)
      (Body.sliceBuffer body l.sizes) l.child.length i v ∧
    out.rows[i]? = some (logical out.children v) := by
  obtain ⟨hi, eq⟩ := List.getElem?_eq_some_iff.mp pos
  have slots := w.1.2.1
  have slot := slots.get (by rw [slots.length_eq]; exact hi) hi
  exact ⟨by simpa only [List.get_eq_getElem, List.getElem_range, eq] using slot,
    by simp [w.2.2, pos]⟩

public theorem charge (w : RowsAt l body out) :
    materialized out.rows = visible out.views := by
  unfold materialized visible
  rw [w.2.2, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro v member
  obtain ⟨i, pos⟩ := List.mem_iff_getElem?.mp member
  apply ListViewInt32.size_eq
  rw [(spans w).2.2.1]
  exact (selected w pos).1.2.2.2.2.2.1

end Silmaril.Proofs.Formats.Feather.V2.LargeListViewInt32
