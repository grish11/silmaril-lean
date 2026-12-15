module

public import Silmaril.Formats.Feather.V2.Temporal.Time.Mixed.Defs
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Time.Mixed.Schema
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Time.Mixed.Groups
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Time.Mixed.Column
import Silmaril.Formats.Feather.V2.Temporal.Metadata.Thms
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Readback
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Date64.Record

namespace Silmaril.Proofs.Formats.Feather.V2.Temporal.Time.Mixed

open Silmaril.Formats.Feather.V2.Temporal
open Silmaril.Formats.Arrow hiding Field Column Error
open Silmaril.Formats.Feather.V2.Temporal.Time.Mixed

variable {limits : ObservationLimits} {sch msg body : KBytes}

public theorem read_iff (w : RecordAt limits.ipc sch msg body) (prior : Nat) (out : Result) :
    readRecord limits sch msg body prior = .ok out ↔
      prior + w.batch.rowCount ≤ limits.totalRows ∧
      w.fields.length * (prior + w.batch.rowCount) ≤ limits.totalCells ∧
      out.fields = w.fields ∧ out.rowCount = w.batch.rowCount ∧
      List.Forall₂ Observes w.values out.columns := by
  obtain ⟨_, ⟨schema⟩⟩ := w.header
  have width := schema.budget
  have cap := w.metadata.budget
  simp only [readRecord, read_schema w.header, Metadata.read_record w.metadata,
    Except.mapError, bind, Except.bind, pure, Except.pure]
  by_cases r : prior + w.batch.rowCount ≤ limits.totalRows
  swap
  · simp [Body.checkBudget, r, Nat.lt_of_not_ge r]
  by_cases c : w.fields.length * (prior + w.batch.rowCount) ≤ limits.totalCells
  swap
  · simp [Body.checkBudget, c, Nat.lt_of_not_ge c, Nat.not_lt.mpr r]
  have row : w.batch.rowCount ≤ prior + w.batch.rowCount := Nat.le_add_left ..
  have plan : MixedFlat.bindBatch {observation := limits} (w.fields.map Field.layout)
      (MixedFlat.Timestamp.recordMetadata w.batch body.len) body =
      .ok ⟨w.assignment, w.source, rfl, w.ordered⟩ := by
    simp [MixedFlat.bindBatch, MixedFlat.Timestamp.recordMetadata, w.source, w.aligned,
      Nat.not_lt.mpr w.size, Nat.not_lt.mpr width, Nat.not_lt.mpr cap,
      budget (row.trans r) ((Nat.mul_le_mul_left _ row).trans c), assigned w.assignment, w.ordered,
      Except.mapError, bind, Except.bind, pure, Except.pure]
  simp only [budget r c, plan, r, c, true_and]
  rcases out with ⟨fs, n, cs⟩
  let e := mapGroups Field.layout w.fields w.assignment (readColumn limits.ipc body)
  have cols : e = .ok cs ↔ List.Forall₂ Observes w.values cs := by
    apply mapGroups_iff w.assignment w.columns
    intro p mem i x h col
    obtain ⟨present, same, fits⟩ := group_fits w.assignment w.ordered mem
    exact column_iff h same fits w.source w.aligned w.size
      ((List.length_pos_of_mem present).trans_le width) cap i col
  change (e >>= fun ys => Except.ok (Result.mk w.fields w.batch.rowCount ys)) = .ok ⟨fs, n, cs⟩ ↔ _
  rw [← cols]
  cases e <;> simp [bind, Except.bind, eq_comm]

private theorem exists_column (x : Raw) : (∃ c, Observes x c) ↔ Valid x := by
  constructor
  · rintro ⟨_, h⟩
    cases h with
    | time valid => exact valid
    | other obs =>
      cases obs with
      | mixed | days => trivial
      | millis h => exact (Date64.whole_iff _).mp ⟨_, h⟩
  · intro h
    cases x with
    | time => exact ⟨_, .time h⟩
    | other y =>
      cases y with
      | mixed => exact ⟨_, .other .mixed⟩
      | days => exact ⟨_, .other .days⟩
      | millis xs =>
        obtain ⟨_, slots⟩ := (Date64.whole_iff xs).mpr h
        exact ⟨_, .other (.millis slots)⟩

private theorem exists_columns (xs : List Raw) :
    (∃ cs, List.Forall₂ Observes xs cs) ↔ ∀ x ∈ xs, Valid x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.forall_mem_cons, ← exists_column, ← ih]
    constructor
    · rintro ⟨_, h⟩
      cases h with | cons a b => exact ⟨⟨_, a⟩, _, b⟩
    · rintro ⟨⟨_, a⟩, _, b⟩
      exact ⟨_, .cons a b⟩

public theorem accepted_iff (w : RecordAt limits.ipc sch msg body) (prior : Nat) :
    (∃ out, readRecord limits sch msg body prior = .ok out) ↔
      prior + w.batch.rowCount ≤ limits.totalRows ∧
      w.fields.length * (prior + w.batch.rowCount) ≤ limits.totalCells ∧
      ∀ x ∈ w.values, Valid x := by
  simp only [read_iff w, ← exists_columns]
  constructor
  · rintro ⟨out, r, c, _, _, cols⟩; exact ⟨r, c, out.columns, cols⟩
  · rintro ⟨r, c, cs, cols⟩; exact ⟨⟨w.fields, w.batch.rowCount, cs⟩, r, c, rfl, rfl, cols⟩

public theorem time_at (w : RecordAt limits.ipc sch msg body) {prior : Nat} {out : Result}
    (read : readRecord limits sch msg body prior = .ok out)
    {i : Nat} {name : String} {u : Time.TimeUnit} (field : w.fields[i]? = some ⟨name, .time u⟩) :
    ∃ g bm data xs, w.assignment.groups[i]? = some g ∧ g.buffers = [bm, data] ∧
      g.node = ⟨xs.length, xs.countP Option.isNone⟩ ∧ xs.length = out.rowCount ∧
      Time.BodyAt limits.ipc body u xs bm data ∧ Time.Valid u xs ∧
      out.fields[i]? = some ⟨name, .time u⟩ ∧ out.columns[i]? = some (.time u xs) := by
  obtain ⟨_, _, fields, rows, obs⟩ := (read_iff w prior out).mp read
  obtain ⟨hf, eq⟩ := List.getElem?_eq_some_iff.mp field
  have hg : i < w.assignment.groups.length := by
    have same := congrArg List.length w.assignment.fieldsExact
    simp only [List.length_map] at same
    rwa [same]
  have hp : i < (w.fields.zip w.assignment.groups).length := by simp [hf, hg]
  have hx := w.columns.length_eq ▸ hp
  have hc := obs.length_eq ▸ hx
  have fits := (group_fits w.assignment w.ordered (List.getElem_mem hp)).2.2
  have wire := w.columns.get hp hx
  have result := obs.get hx hc
  simp only [List.get_eq_getElem, List.getElem_zip, eq] at wire fits result
  rw [fields, field, List.getElem?_eq_getElem hg, List.getElem?_eq_getElem hc]
  generalize w.values[i] = x at wire result
  generalize out.columns[i] = c at result ⊢
  cases wire with
  | @time _ _ xs bm data pair node bits words slots =>
    cases result with
    | time valid =>
      have len : xs.length = w.batch.rowCount := by
        simpa [node] using w.assignment.groups[i].rowsExact
      exact ⟨_, bm, data, xs, rfl, pair, node, len.trans rows.symm,
        ⟨len.le.trans w.metadata.budget, w.source, w.aligned, w.size, pair ▸ fits, bits, words, slots⟩,
        valid, rfl, rfl⟩

end Silmaril.Proofs.Formats.Feather.V2.Temporal.Time.Mixed
