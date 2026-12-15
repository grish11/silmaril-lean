module

public import Silmaril.Formats.Feather.V2.Decimal128.Mixed.Defs
import Silmaril.Proofs.Formats.Feather.V2.Decimal128.Mixed.Schema
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Time.Mixed.Groups
import Silmaril.Proofs.Formats.Feather.V2.Decimal128.Mixed.Column
import Silmaril.Formats.Feather.V2.Temporal.Metadata.Thms
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Readback
import Silmaril.Formats.Feather.V2.Temporal.Time.Mixed.Thms
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Duration.Mixed.Record
import Batteries.Data.List.Lemmas

namespace Silmaril.Proofs.Formats.Feather.V2.Decimal128.Mixed

open Silmaril.Formats.Feather.V2 Silmaril.Formats.Feather.V2.Temporal Temporal
open Silmaril.Formats.Arrow hiding Field Column Error
open Silmaril.Formats.Feather.V2.Decimal128.Mixed

variable {limits : ObservationLimits} {sch msg body : KBytes}

private theorem assigned {rows : Nat} {nodes : List FieldNode} {buffers : List Buffer}
    {fs : List Field}
    (a : MixedFlat.Assignment rows (fs.map Field.layout) nodes [] buffers) :
    MixedFlat.assign rows (fs.map Field.layout) nodes [] buffers 0 = .ok a := by
  have primitive : ∀ g ∈ a.groups, g.field.kind.isView = false := by
    intro g hg
    obtain ⟨f, _, eq⟩ := List.mem_map.mp (a.fieldsExact ▸ List.mem_map_of_mem hg)
    rw [← eq]
    unfold Field.layout
    split
    · rfl
    · unfold Silmaril.Formats.Feather.V2.Temporal.Duration.Mixed.Field.layout; split <;> rfl
  have h := assign_groups a.groups 0 primitive
  rw [a.fieldsExact, a.nodesExact, a.buffersExact] at h
  obtain ⟨rest, hr, eq⟩ := h
  cases rest; cases a; cases eq
  exact hr

private theorem layout_iff (w : LayoutAt limits.ipc sch msg body) (prior : Nat) (out : Result) :
    readRecord limits sch msg body prior = .ok out ↔
      prior + w.batch.rowCount ≤ limits.totalRows ∧
      w.fields.length * (prior + w.batch.rowCount) ≤ limits.totalCells ∧
      out.fields = w.fields ∧ out.rowCount = w.batch.rowCount ∧
      Time.Mixed.mapGroups Field.layout w.fields w.assignment (readColumn limits.ipc body) = .ok out.columns := by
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
  let e := Time.Mixed.mapGroups Field.layout w.fields w.assignment (readColumn limits.ipc body)
  change (e >>= fun ys => Except.ok (Result.mk w.fields w.batch.rowCount ys)) = .ok ⟨fs, n, cs⟩ ↔
    fs = w.fields ∧ n = w.batch.rowCount ∧ e = .ok cs
  cases e <;> simp [bind, Except.bind, eq_comm]

public theorem read_iff (w : RecordAt limits.ipc sch msg body) (prior : Nat) (out : Result) :
    readRecord limits sch msg body prior = .ok out ↔
      prior + w.batch.rowCount ≤ limits.totalRows ∧
      w.fields.length * (prior + w.batch.rowCount) ≤ limits.totalCells ∧
      out.fields = w.fields ∧ out.rowCount = w.batch.rowCount ∧
      List.Forall₂ Observes w.values out.columns := by
  obtain ⟨_, ⟨schema⟩⟩ := w.header
  have cols : Time.Mixed.mapGroups Field.layout w.fields w.assignment (readColumn limits.ipc body)
      = .ok out.columns ↔ List.Forall₂ Observes w.values out.columns := by
    apply Silmaril.Formats.Feather.V2.Temporal.Time.Mixed.mapGroups_iff w.assignment w.columns
    intro p mem i x h col
    obtain ⟨present, same, fits⟩ := Time.Mixed.group_fits w.assignment w.ordered mem
    exact column_iff h same fits w.source w.aligned w.size
      ((List.length_pos_of_mem present).trans_le schema.budget) w.metadata.budget i col
  rw [layout_iff w.toLayoutAt, cols]

private theorem exists_column (x : Raw) : (∃ c, Observes x c) ↔ Valid x := by
  cases x with
  | decimal => exact ⟨fun _ => trivial, fun _ => ⟨_, .decimal⟩⟩
  | other x =>
    change _ ↔ Duration.Mixed.Valid x
    rw [← Duration.Mixed.exists_column]
    constructor
    · rintro ⟨_, h⟩; cases h with | other h => exact ⟨_, h⟩
    · rintro ⟨_, h⟩; exact ⟨_, .other h⟩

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

public theorem decimal_at (w : LayoutAt limits.ipc sch msg body) {prior : Nat} {out : Result}
    (read : readRecord limits sch msg body prior = .ok out)
    {i : Nat} {name : String} {params : Decimal128.Parameters}
    (field : w.fields[i]? = some ⟨name, .decimal params⟩) :
    ∃ g bm data xs, w.assignment.groups[i]? = some g ∧ g.buffers = [bm, data] ∧
      g.node = ⟨xs.length, xs.countP Option.isNone⟩ ∧ xs.length = out.rowCount ∧
      BuffersFit body.len 0 [bm, data] ∧ WordsAt body bm data xs ∧
      out.fields[i]? = some ⟨name, .decimal params⟩ ∧ out.columns[i]? = some (.decimal params xs) := by
  obtain ⟨_, _, fields, rows, cols⟩ := (layout_iff w prior out).mp read
  obtain ⟨hf, eq⟩ := List.getElem?_eq_some_iff.mp field
  have hg : i < w.assignment.groups.length := by
    have same := congrArg List.length w.assignment.fieldsExact
    simp only [List.length_map] at same
    rwa [same]
  have hp : i < (w.fields.zip w.assignment.groups).length := by simp [hf, hg]
  have fits := (Time.Mixed.group_fits w.assignment w.ordered (List.getElem_mem hp)).2.2
  rw [Time.Mixed.mapGroups, List.mapM_eq_ok_iff_forall₂] at cols
  have hj : i < (w.fields.zip w.assignment.groups).zipIdx.length := by simpa using hp
  have hc := cols.length_eq ▸ hj
  have result := cols.get hj hc
  simp only [List.get_eq_getElem, List.getElem_zipIdx, List.getElem_zip, Nat.zero_add, eq] at result fits
  obtain ⟨bm, data, xs, pair, node, len, wire, observed⟩ := decimal_words result
  rw [fields, field, List.getElem?_eq_getElem hg, List.getElem?_eq_getElem hc, observed]
  exact ⟨_, bm, data, xs, rfl, pair, node, len.trans rows.symm, pair ▸ fits, wire, rfl, rfl⟩

public theorem short_decimal (w : LayoutAt limits.ipc sch msg body) {prior i : Nat}
    {name : String} {params : Decimal128.Parameters}
    {g : MixedFlat.Group w.batch.rowCount} {bm data : Buffer}
    (field : w.fields[i]? = some ⟨name, .decimal params⟩) (group : w.assignment.groups[i]? = some g)
    (pair : g.buffers = [bm, data]) (short : data.length < 16 * w.batch.rowCount) :
    ¬ ∃ out, readRecord limits sch msg body prior = .ok out := by
  rintro ⟨out, read⟩
  obtain ⟨h, _, _, xs, pos, buffers, node, _, _, words, _⟩ := decimal_at w read field
  cases Option.some.inj (group.symm.trans pos)
  cases pair.symm.trans buffers
  have len : xs.length = w.batch.rowCount := by simpa [node] using g.rowsExact
  exact Nat.not_lt_of_ge (len ▸ words.words) short

end Silmaril.Proofs.Formats.Feather.V2.Decimal128.Mixed
