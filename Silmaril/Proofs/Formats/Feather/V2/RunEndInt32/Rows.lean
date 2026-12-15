module

public import Silmaril.Formats.Feather.V2.RunEndInt32.Defs
import all Silmaril.Formats.Feather.V2.RunEndInt32.Reader.Defs
import all Silmaril.Proofs.Formats.Feather.V2.DenseUnionInt32.Rows
import Silmaril.Formats.Arrow.Body.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.RunEndInt32

open Silmaril.Formats.Arrow hiding readRows
open Silmaril.Formats.Arrow.ListInt32
open Silmaril.Formats.Feather.V2.RunEndInt32

variable {body : KBytes} {l : Layout} {runs : List Run} {out : Decoded}

private theorem run_iff (xs ys : List (Option Int32)) (i : Nat) (r : Run) :
    runAt xs.toArray ys.toArray i = .ok r ↔ Slot xs ys i r := by
  cases r
  cases a : xs[i]? with
  | none => simp [runAt, Slot, a]
  | some x =>
    cases x <;> cases b : ys[i]? <;> simp [runAt, Slot, a, b, pure, Except.pure]

private theorem runs_iff : readRuns l body = .ok runs ↔ RunsAt l body runs := by
  constructor
  · intro h
    unfold readRuns at h
    split at h <;> try contradiction
    rename_i fit
    cases ex : Body.readColumn l.ends (l.endColumn body) with
    | error e => simp [ex, Except.mapError, bind, Except.bind] at h
    | ok xs =>
      cases vy : Body.readColumn l.values (l.valueColumn body) with
      | error e => simp [ex, vy, Except.mapError, bind, Except.bind] at h
      | ok ys =>
        simp only [ex, vy, Except.mapError, bind, Except.bind] at h
        exact ⟨not_not.mp fit, xs, ys, (Body.readColumn_iff ..).mp ex, (Body.readColumn_iff ..).mp vy,
          (DenseUnionInt32.ordered (run_iff _ _) ..).mp h⟩
  · rintro ⟨fit, xs, ys, ex, vy, slots⟩
    simp [readRuns, fit, (Body.readColumn_iff ..).mpr ex, (Body.readColumn_iff ..).mpr vy,
      (DenseUnionInt32.ordered (run_iff _ _) ..).mpr slots, Except.mapError, bind, Except.bind]

public theorem unique {other : List Run} (a : RunsAt l body runs) (b : RunsAt l body other) :
    runs = other :=
  Except.ok.inj ((runs_iff.mpr a).symm.trans (runs_iff.mpr b))

private theorem valid_iff (n prev : Nat) (rs : List Run) :
    validEnds n prev rs = true ↔ EndsAt n prev rs := by
  induction rs generalizing prev with
  | nil => simp [validEnds, EndsAt]
  | cons r rs ih => simp [validEnds, EndsAt, ih, and_assoc]

private theorem expand_eq (prev : Nat) (acc : List (Option Int32)) (rs : List Run) :
    expand prev acc rs = acc.reverse ++ logical prev rs := by
  induction rs generalizing prev acc with
  | nil => simp [expand, logical]
  | cons r rs ih => simp [expand, logical, ih, List.reverse_append, List.append_assoc]

private theorem rows_iff : readRows l body = .ok out ↔ RowsAt l body out := by
  cases out with
  | mk rs rows =>
    unfold RowsAt
    rw [← runs_iff, ← valid_iff]
    unfold readRows
    cases readRuns l body with
    | error e => simp [bind, Except.bind]
    | ok xs =>
      by_cases eq : xs = rs
      · subst xs
        cases v : validEnds l.parent.length 0 rs <;> simp [v, expand_eq, bind, Except.bind, pure, Except.pure]
        exact eq_comm
      · cases v : validEnds l.parent.length 0 xs <;> simp [v, eq, bind, Except.bind, pure, Except.pure]

private theorem length_eq {n prev : Nat} (w : EndsAt n prev runs) :
    prev + (logical prev runs).length = n := by
  induction runs generalizing prev with
  | nil => exact w
  | cons r rs ih =>
    obtain ⟨lt, _, tail⟩ := w
    have rest := ih tail
    simp only [logical, List.length_append, List.length_replicate]
    omega

public theorem spans (w : RowsAt l body out) :
    out.rows.length = l.parent.length ∧ l.parent.nullCount = 0 ∧ l.ends.nullCount = 0 ∧
      l.ends.length = out.runs.length ∧ l.values.length = out.runs.length ∧
      l.childCount = 2 * out.runs.length ∧
      4 * out.runs.length ≤ (Body.sliceBuffer body l.endData).len ∧
      4 * out.runs.length ≤ (Body.sliceBuffer body l.valueData).len := by
  obtain ⟨⟨⟨_, pn, en, same, _⟩, _, _, ends, vals, slots⟩, order, rows⟩ := w
  have count : l.ends.length = out.runs.length := by simpa using slots.length_eq
  have height := length_eq order
  rw [rows, ← count]
  refine ⟨by simpa using height, pn, en, rfl, same.symm, by unfold Layout.childCount; omega, ends.2.1, ?_⟩
  rw [same]
  exact vals.2.1

public theorem physical (w : RunsAt l body runs) {i : Nat} {r : Run} (pos : runs[i]? = some r) :
    Body.CellWire (l.endColumn body) i (some (.int32 r.stop)) ∧
    Body.CellWire (l.valueColumn body) i (r.value.map Value.int32) := by
  obtain ⟨_, _, _, ends, vals, slots⟩ := w
  obtain ⟨hi, eq⟩ := List.getElem?_eq_some_iff.mp pos
  have slot := slots.get (by rw [slots.length_eq]; exact hi) hi
  simp only [List.get_eq_getElem, List.getElem_range, eq] at slot
  exact ⟨(DenseUnionInt32.chosen ends slot.1).2, (DenseUnionInt32.chosen vals slot.2).2⟩

private theorem ordered {n prev : Nat} (w : EndsAt n prev runs) :
    (∀ r ∈ runs, (prev : Int) < r.stop.toInt ∧ r.endIndex ≤ n) ∧
    runs.Pairwise (fun a b => a.stop.toInt < b.stop.toInt) ∧
    (∀ r, runs.getLast? = some r → r.endIndex = n) := by
  induction runs generalizing prev with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨before, bound, tail⟩ := w
    obtain ⟨all, increasing, last⟩ := ih tail
    have first : (prev : Int) < x.stop.toInt := by unfold Run.endIndex at before; omega
    have forward : ∀ r ∈ xs, x.stop.toInt < r.stop.toInt := by
      intro r mem
      have h := (all r mem).1
      unfold Run.endIndex at h
      omega
    refine ⟨?_, .cons forward increasing, ?_⟩
    · intro r mem
      rcases List.mem_cons.mp mem with rfl | rest
      · exact ⟨first, bound⟩
      · exact ⟨first.trans (forward r rest), (all r rest).2⟩
    · cases xs with
      | nil => simpa [EndsAt] using tail
      | cons y ys => simpa using last

public theorem endpoints (w : RowsAt l body out) :
    (out.runs = [] ↔ l.parent.length = 0) ∧
    (∀ r ∈ out.runs, 0 < r.stop.toInt ∧ r.endIndex ≤ l.parent.length) ∧
    out.runs.Pairwise (fun a b => a.stop.toInt < b.stop.toInt) ∧
    (∀ r, out.runs.getLast? = some r → r.endIndex = l.parent.length) := by
  have h := w.2.1
  refine ⟨?_, ordered h⟩
  cases eq : out.runs with
  | nil => simpa [eq, EndsAt, eq_comm] using h
  | cons r rs =>
    rw [eq] at h
    have lt := h.1.trans_le h.2.1
    simp [Nat.ne_of_gt lt]

private theorem lookup {n prev : Nat} (w : EndsAt n prev runs) (i : Nat) :
    (logical prev runs)[i]? = (runs.find? (fun r => prev + i < r.endIndex)).map Run.value := by
  induction runs generalizing prev i with
  | nil => simp [logical]
  | cons r rs ih =>
    obtain ⟨lt, _, tail⟩ := w
    by_cases h : prev + i < r.endIndex
    · have inside : i < r.endIndex - prev := by omega
      simp [logical, List.getElem?_append, inside, h]
    · have outside : ¬ i < r.endIndex - prev := by omega
      have step : r.endIndex + (i - (r.endIndex - prev)) = prev + i := by omega
      simp [logical, List.getElem?_append, outside, h, ih tail, step]

public theorem selected (w : RowsAt l body out) (i : Nat) :
    out.rows[i]? = (out.runs.find? (fun r => i < r.endIndex)).map Run.value := by
  rw [w.2.2]
  simpa using lookup w.2.1 i

end Silmaril.Proofs.Formats.Feather.V2.RunEndInt32
