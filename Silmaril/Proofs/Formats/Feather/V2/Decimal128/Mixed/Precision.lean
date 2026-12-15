module

public import Silmaril.Formats.Feather.V2.Decimal128.Mixed.Defs
import all Silmaril.Formats.Feather.V2.Decimal128.Mixed.Reader.Defs
import all Silmaril.Proofs.Formats.Feather.V2.Decimal128.Record
import Silmaril.Proofs.Formats.Feather.V2.Decimal128.Mixed.Record

namespace Silmaril.Proofs.Formats.Feather.V2.Decimal128.Mixed

open Silmaril.Formats.Feather.V2.Decimal128.Mixed

private theorem fits_iff {x : Raw} {c : Column} (obs : Observes x c) :
    fits c = true ↔ Fits x := by
  cases obs with
  | decimal => exact Decimal128.precision_iff ..
  | other _ => simp [fits, Fits]

private theorem check_iff {xs : List Raw} {cs : List Column} (obs : List.Forall₂ Observes xs cs) (i : Nat) :
    check i cs = .ok () ↔ ∀ x ∈ xs, Fits x := by
  induction obs generalizing i with
  | nil => simp [check]
  | @cons x c xs cs head _ ih =>
    rw [check, List.forall_mem_cons, ← fits_iff head]
    cases fits c <;> simp [ih]

private theorem first_bad {x : Raw} {tail : List Raw} {cs : List Column} (before : List Raw)
    (obs : List.Forall₂ Observes (before ++ x :: tail) cs)
    (good : ∀ y ∈ before, Fits y) (bad : ¬ Fits x) (i : Nat) :
    check i cs = .error (.precision (i + before.length)) := by
  induction before generalizing cs i with
  | nil =>
    cases obs with
    | cons head _ => simp [check, fits_iff head, bad]
  | cons a xs ih =>
    obtain ⟨ha, rest⟩ := List.forall_mem_cons.mp good
    cases obs with
    | cons head more =>
      rw [check, ite_eq_left ((fits_iff head).mpr ha), ih more rest]
      simp [Nat.add_assoc, Nat.add_comm 1]

variable {limits : Silmaril.Formats.Arrow.ObservationLimits} {sch msg body : KBytes}

public theorem checked_iff (w : RecordAt limits.ipc sch msg body) (prior : Nat) (out : Result) :
    readChecked limits sch msg body prior = .ok out ↔
      prior + w.batch.rowCount ≤ limits.totalRows ∧
      w.fields.length * (prior + w.batch.rowCount) ≤ limits.totalCells ∧
      out.fields = w.fields ∧ out.rowCount = w.batch.rowCount ∧
      List.Forall₂ Observes w.values out.columns ∧ ∀ x ∈ w.values, Fits x := by
  simp only [← and_assoc]
  have physical := read_iff w prior out
  simp only [← and_assoc] at physical
  rw [← physical]
  unfold readChecked
  cases h : readRecord limits sch msg body prior with
  | error e => simp [Except.mapError, bind, Except.bind]
  | ok y =>
    have obs := ((read_iff w prior y).mp h).2.2.2.2
    rw [← check_iff obs 0]
    cases hc : check 0 y.columns <;> simp [hc, Except.mapError, bind, Except.bind, pure, Except.pure]

public theorem checked_accepted_iff (w : RecordAt limits.ipc sch msg body) (prior : Nat) :
    (∃ out, readChecked limits sch msg body prior = .ok out) ↔
      prior + w.batch.rowCount ≤ limits.totalRows ∧
      w.fields.length * (prior + w.batch.rowCount) ≤ limits.totalCells ∧
      (∀ x ∈ w.values, Valid x) ∧ (∀ x ∈ w.values, Fits x) := by
  have perOutput (out : Result) :
      readChecked limits sch msg body prior = .ok out ↔
        readRecord limits sch msg body prior = .ok out ∧ ∀ x ∈ w.values, Fits x := by
    simp only [checked_iff w, read_iff w, and_assoc]
  simp only [perOutput, exists_and_right, accepted_iff w, and_assoc]

public theorem precision_error (w : RecordAt limits.ipc sch msg body) {prior : Nat} {cs : List Column}
    (rows : prior + w.batch.rowCount ≤ limits.totalRows)
    (cells : w.fields.length * (prior + w.batch.rowCount) ≤ limits.totalCells)
    (obs : List.Forall₂ Observes w.values cs)
    {before tail : List Raw} {x : Raw} (split : w.values = before ++ x :: tail)
    (good : ∀ y ∈ before, Fits y) (bad : ¬ Fits x) :
    readRecord limits sch msg body prior = .ok ⟨w.fields, w.batch.rowCount, cs⟩ ∧
      readChecked limits sch msg body prior = .error (.precision before.length) := by
  have physical := (read_iff w prior ⟨w.fields, w.batch.rowCount, cs⟩).mpr ⟨rows, cells, rfl, rfl, obs⟩
  have err := first_bad before (split ▸ obs) good bad 0
  exact ⟨physical, by simp [readChecked, physical, err, Except.mapError, bind, Except.bind]⟩

end Silmaril.Proofs.Formats.Feather.V2.Decimal128.Mixed
