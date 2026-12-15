module

public import Silmaril.Formats.Feather.V2.Decimal128.Mixed.Compressed.Defs
import all Silmaril.Formats.Feather.V2.Decimal128.Mixed.Compressed.Reader.Defs
import all Silmaril.Proofs.Formats.Feather.V2.Decimal128.Mixed.Precision
import Silmaril.Proofs.Formats.Feather.V2.Decimal128.Mixed.Compressed.Record

namespace Silmaril.Proofs.Formats.Feather.V2.Decimal128.Mixed.Compressed

open Silmaril.Formats.Feather.V2.Decimal128 hiding readChecked readRecord
open Silmaril.Formats.Feather.V2.Decimal128.Mixed.Compressed
open Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed.Compressed (Limits)

variable {limits : Limits} {sch msg body : KBytes} {prior : Nat}

public theorem physical_error {e : Error} (h : readRecord limits sch msg body prior = .error e) :
    readChecked limits sch msg body prior = .error e := by
  rw [readChecked, h]
  rfl

variable (w : RecordAt limits sch msg body)

public theorem checked_iff (prior : Nat) (out : Mixed.Result) :
    readChecked limits sch msg body prior = .ok out ↔ Within w prior ∧
      out.fields = w.fields ∧ out.rowCount = w.batch.rowCount ∧
      List.Forall₂ Mixed.Observes w.values out.columns ∧ ∀ x ∈ w.values, Mixed.Fits x := by
  have physical := read_iff w prior out
  simp only [← and_assoc] at physical ⊢
  rw [← physical]
  unfold readChecked
  cases h : readRecord limits sch msg body prior with
  | error e => simp [bind, Except.bind]
  | ok y =>
    have obs := ((read_iff w prior y).mp h).2.2.2
    rw [← check_iff obs 0]
    cases hc : Mixed.check 0 y.columns <;> simp [hc, Except.mapError, bind, Except.bind, pure, Except.pure]

public theorem checked_accepted_iff (prior : Nat) :
    (∃ out, readChecked limits sch msg body prior = .ok out) ↔ Within w prior ∧
      (∀ x ∈ w.values, Mixed.Valid x) ∧ (∀ x ∈ w.values, Mixed.Fits x) := by
  have perOutput (out : Mixed.Result) :
      readChecked limits sch msg body prior = .ok out ↔
        readRecord limits sch msg body prior = .ok out ∧ ∀ x ∈ w.values, Mixed.Fits x := by
    simp only [checked_iff w, read_iff w, and_assoc]
  simp only [perOutput, exists_and_right, accepted_iff w, and_assoc]

public theorem precision_error (cap : Within w prior) {cs : List Mixed.Column}
    (obs : List.Forall₂ Mixed.Observes w.values cs)
    {before tail : List Mixed.Raw} {x : Mixed.Raw} (split : w.values = before ++ x :: tail)
    (good : ∀ y ∈ before, Mixed.Fits y) (bad : ¬ Mixed.Fits x) :
    readRecord limits sch msg body prior = .ok ⟨w.fields, w.batch.rowCount, cs⟩ ∧
      readChecked limits sch msg body prior = .error (.precision before.length) := by
  have physical := (read_iff w prior ⟨w.fields, w.batch.rowCount, cs⟩).mpr ⟨cap, rfl, rfl, obs⟩
  have err := first_bad before (split ▸ obs) good bad 0
  exact ⟨physical, by simp [readChecked, physical, err, checkError, Except.mapError, bind, Except.bind]⟩

end Silmaril.Proofs.Formats.Feather.V2.Decimal128.Mixed.Compressed
