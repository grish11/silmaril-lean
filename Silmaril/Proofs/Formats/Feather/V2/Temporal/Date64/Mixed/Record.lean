module

public import Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed.Defs
import Silmaril.Formats.Feather.V2.Temporal.Metadata.Date64.Mixed.Thms
import Silmaril.Formats.Feather.V2.Temporal.Metadata.Thms
import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Thms
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Readback
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.MixedDay.Column
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Date64.Record

namespace Silmaril.Proofs.Formats.Feather.V2.Temporal.Date64.Mixed

open Silmaril.Formats Silmaril.Formats.Feather.V2.Temporal
open Silmaril.Formats.Arrow hiding Field Column Error
open Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed

private theorem bindings {fs : List SchemaReader.Field} {gs : List Field}
    (w : List.Forall₂ Binding fs gs) (i : Nat) :
    (fs.zipIdx i).mapM (fun (f, j) => bindField f j) = .ok gs := by
  induction w generalizing i with
  | nil => rfl
  | @cons f g _ _ h _ ih =>
    have head : bindField f i = .ok g := by
      cases h with
      | day | millis => rfl
      | mixed h =>
        cases h with
        | int32 | utf8 => rfl
        | timestamp z => rcases z with rfl | rfl <;> rfl
    simp only [List.zipIdx_cons, List.mapM_cons, head, ih]
    rfl

private theorem bind_iff {α β ε : Type} (e : Except ε α) (k : α → Except ε β) (b : β) :
    (e >>= k) = .ok b ↔ ∃ a, e = .ok a ∧ k a = .ok b := by
  cases e <;> simp [bind, Except.bind]

private theorem mapped {α ε δ : Type} (e : Except ε α) (wrap : ε → δ) (a : α) :
    e.mapError wrap = .ok a ↔ e = .ok a := by
  cases e <;> simp [Except.mapError]

variable {ipc : Limits} {body : KBytes} {rows : Nat}

private theorem column_iff {g : MixedFlat.Group rows} {f : Field} {x : Raw}
    (w : Physical body g f x) (layout : g.field = f.layout)
    (ordered : BuffersFit body.len 0 g.buffers)
    (wf : body.wf = true) (align : body.len % 8 = 0) (size : body.len ≤ ipc.bodyBytes)
    (width : 0 < ipc.fields) (cap : rows ≤ ipc.rows) (i : Nat) (c : Column) :
    readColumn ipc body i f g = .ok c ↔ Observes x c := by
  cases w with
  | mixed wire =>
    rw [readColumn, read_column wire layout wf align size width cap]
    constructor
    · intro h; cases Except.ok.inj h; exact .mixed
    · intro h; cases h; rfl
  | @days name xs wire =>
    have h := MixedDay.day_at (logical := [⟨name, true, .date .day⟩]) (groups := [g])
      wf size cap (.cons .day .nil) (by simpa using ordered) (.cons wire .nil) (i := 0) rfl
    obtain ⟨_, _, group, values, _, _, decoded⟩ := h
    cases Option.some.inj group
    cases MixedFlat.Timestamp.Column.int32.inj (Option.some.inj values)
    rw [readColumn, DateValues.Unit.code, decoded]
    constructor
    · intro h; cases Except.ok.inj h; exact .days
    · intro h; cases h; rfl
  | @millis name xs bm data pair node bits words slots =>
    have len : xs.length = rows := by simpa [node] using g.rowsExact
    have eq : (⟨rows, [g.node], g.buffers⟩ : RecordBatch) = Date64.record xs bm data := by
      simp [Date64.record, node, pair, len]
    rw [readColumn, DateValues.Unit.code, eq, bind_iff]
    simp only [mapped, body_iff wf size (len.le.trans cap) (pair ▸ ordered) bits words slots,
      pure, Except.pure, Except.ok.injEq]
    constructor
    · rintro ⟨ds, h, rfl⟩; exact .millis h
    · intro h; cases h with | millis slots => exact ⟨_, slots, rfl⟩

private theorem columns_iff {fs : List Field} {gs : List (MixedFlat.Group rows)} {xs : List Raw}
    (w : PhysicalColumns body fs gs xs) (layout : gs.map MixedFlat.Group.field = fs.map Field.layout)
    (ordered : BuffersFit body.len 0 (gs.flatMap MixedFlat.Group.buffers))
    (wf : body.wf = true) (align : body.len % 8 = 0) (size : body.len ≤ ipc.bodyBytes)
    (width : fs.length ≤ ipc.fields) (cap : rows ≤ ipc.rows) (i : Nat) (cs : List Column) :
    readColumns ipc body i fs gs = .ok cs ↔ List.Forall₂ Observes xs cs := by
  induction w generalizing i cs with
  | nil => cases cs <;> simp [readColumns]
  | @cons f fs g gs x xs head tail ih =>
    obtain ⟨first, rest⟩ := List.cons.inj layout
    obtain ⟨front, back⟩ := MixedDay.split_buffers (xs := g.buffers) ordered
    simp only [List.length_cons] at width
    rw [readColumns, bind_iff]
    simp only [bind_iff, column_iff head first front wf align size (by omega) cap,
      ih rest back (by omega), pure, Except.pure, Except.ok.injEq]
    constructor
    · rintro ⟨_, h, _, t, rfl⟩; exact .cons h t
    · intro h; cases h with | cons a b => exact ⟨_, a, _, b, rfl⟩

private theorem assigned {fs : List Field} {nodes : List FieldNode} {buffers : List Buffer}
    (a : MixedFlat.Assignment rows (fs.map Field.layout) nodes [] buffers) :
    MixedFlat.assign rows (fs.map Field.layout) nodes [] buffers 0 = .ok a := by
  have primitive : ∀ g ∈ a.groups, g.field.kind.isView = false := by
    intro g hg
    obtain ⟨f, _, eq⟩ := List.mem_map.mp (a.fieldsExact ▸ List.mem_map_of_mem hg)
    rw [← eq]
    cases f <;> rfl
  have h := assign_groups a.groups 0 primitive
  rw [a.fieldsExact, a.nodesExact, a.buffersExact] at h
  obtain ⟨rest, hr, eq⟩ := h
  cases rest; cases a; cases eq
  exact hr

variable {limits : ObservationLimits} {sch msg : KBytes}

public theorem read_iff (w : RecordAt limits.ipc sch msg body) (prior : Nat) (out : Result) :
    readRecord limits sch msg body prior = .ok out ↔
      prior + w.batch.rowCount ≤ limits.totalRows ∧
      w.fields.length * (prior + w.batch.rowCount) ≤ limits.totalCells ∧
      out.schema = w.schema ∧ out.rowCount = w.batch.rowCount ∧
      List.Forall₂ Observes w.values out.columns := by
  obtain ⟨_, ⟨schema⟩⟩ := w.header
  have width := w.binding.length_eq.symm.le.trans schema.budget
  have cap := w.metadata.budget
  simp only [readRecord, Metadata.Date64.Mixed.read_schema w.header, Metadata.read_record w.metadata,
    schema.little, ne_eq, not_true_eq_false, ↓reduceIte, bindings w.binding,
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
  have cols := columns_iff w.columns w.assignment.fieldsExact (w.assignment.buffersExact.symm ▸ w.ordered)
    w.source w.aligned w.size width cap 0
  rcases out with ⟨s, n, cs⟩
  change ((readColumns limits.ipc body 0 w.fields w.assignment.groups) >>=
    fun ys => Except.ok (Result.mk w.schema w.batch.rowCount ys)) = .ok ⟨s, n, cs⟩ ↔ _
  rw [← cols]
  cases readColumns limits.ipc body 0 w.fields w.assignment.groups <;> simp [bind, Except.bind, eq_comm]

private theorem exists_columns (xs : List Raw) :
    (∃ cs, List.Forall₂ Observes xs cs) ↔ Aligned xs := by
  constructor
  · rintro ⟨cs, h⟩
    induction h with
    | nil => simp [Aligned]
    | cons head _ ih =>
      intro vs hv
      rcases List.mem_cons.mp hv with eq | rest
      · cases eq
        cases head with | millis h => exact (whole_iff vs).mp ⟨_, h⟩
      · exact ih vs rest
  · intro h
    induction xs with
    | nil => exact ⟨[], .nil⟩
    | cons x xs ih =>
      obtain ⟨cs, tail⟩ := ih (fun vs hv => h vs (List.mem_cons_of_mem _ hv))
      cases x with
      | mixed _ => exact ⟨_, .cons .mixed tail⟩
      | days _ => exact ⟨_, .cons .days tail⟩
      | millis vs =>
        obtain ⟨ds, slots⟩ := (whole_iff vs).mpr (h vs List.mem_cons_self)
        exact ⟨_, .cons (.millis slots) tail⟩

public theorem accepted_iff (w : RecordAt limits.ipc sch msg body) (prior : Nat) :
    (∃ out, readRecord limits sch msg body prior = .ok out) ↔
      prior + w.batch.rowCount ≤ limits.totalRows ∧
      w.fields.length * (prior + w.batch.rowCount) ≤ limits.totalCells ∧ Aligned w.values := by
  simp only [read_iff w, ← exists_columns]
  constructor
  · rintro ⟨out, r, c, _, _, cols⟩; exact ⟨r, c, out.columns, cols⟩
  · rintro ⟨r, c, cs, cols⟩; exact ⟨⟨w.schema, w.batch.rowCount, cs⟩, r, c, rfl, rfl, cols⟩

end Silmaril.Proofs.Formats.Feather.V2.Temporal.Date64.Mixed
