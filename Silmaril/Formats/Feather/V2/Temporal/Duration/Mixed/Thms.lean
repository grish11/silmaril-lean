module

public import Silmaril.Formats.Feather.V2.Temporal.Duration.Mixed.Defs
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Duration.Mixed.Schema
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Duration.Mixed.Column
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Duration.Mixed.Record

/-! Exact readback under independent membership for delimited uncompressed
little-endian IPC V5 records. All fields are nullable. Companions include
Time, DATE32, DATE64, unzoned/UTC timestamp, INT32 and ordinary UTF8. No
converse from arbitrary mixed metadata or file framing is asserted. -/

public section

namespace Silmaril.Formats.Feather.V2.Temporal.Duration.Mixed

open Arrow

/-- Keep names, repeated positions, exact Duration units and companion types. -/
theorem read_schema {s : KBytes} {ipc : Limits} {fs : List Field} (w : SchemaMessage ipc s fs) :
    readSchema ipc s = .ok fs :=
  Proofs.Formats.Feather.V2.Temporal.Duration.Mixed.read_schema w

/-- Column readback at the original body offsets. -/
theorem column_iff {ipc : Limits} {body : KBytes} {rows : Nat}
    {g : MixedFlat.Group rows} {f : Field} {x : Raw}
    (w : Physical body g f x) (layout : g.field = f.layout)
    (ordered : BuffersFit body.len 0 g.buffers)
    (wf : body.wf = true) (align : body.len % 8 = 0) (size : body.len ≤ ipc.bodyBytes)
    (width : 0 < ipc.fields) (cap : rows ≤ ipc.rows) (i : Nat) (c : Column) :
    readColumn ipc body i f g = .ok c ↔ Observes x c :=
  Proofs.Formats.Feather.V2.Temporal.Duration.Mixed.column_iff w layout ordered wf align size width cap i c

variable {limits : ObservationLimits} {sch msg body : KBytes}

/-- Exact ordered output with the original logical tags and cumulative budgets. -/
theorem read_iff (w : RecordAt limits.ipc sch msg body) (prior : Nat) (out : Result) :
    readRecord limits sch msg body prior = .ok out ↔
      prior + w.batch.rowCount ≤ limits.totalRows ∧
      w.fields.length * (prior + w.batch.rowCount) ≤ limits.totalCells ∧
      out.fields = w.fields ∧ out.rowCount = w.batch.rowCount ∧
      List.Forall₂ Observes w.values out.columns :=
  Proofs.Formats.Feather.V2.Temporal.Duration.Mixed.read_iff w prior out

/-- Duration places no restriction on signed counts. Companion validity is unchanged. -/
theorem accepted_iff (w : RecordAt limits.ipc sch msg body) (prior : Nat) :
    (∃ out, readRecord limits sch msg body prior = .ok out) ↔
      prior + w.batch.rowCount ≤ limits.totalRows ∧
      w.fields.length * (prior + w.batch.rowCount) ≤ limits.totalCells ∧
      ∀ x ∈ w.values, Valid x :=
  Proofs.Formats.Feather.V2.Temporal.Duration.Mixed.accepted_iff w prior

/-- Even without any column witnesses, success on an independent layout
recovers every Duration word, including under nulls, at its original ordinal. -/
theorem duration_at (w : LayoutAt limits.ipc sch msg body) {prior : Nat} {out : Result}
    (read : readRecord limits sch msg body prior = .ok out)
    {i : Nat} {name : String} {u : Duration.TimeUnit} (field : w.fields[i]? = some ⟨name, .duration u⟩) :
    ∃ g bm data xs, w.assignment.groups[i]? = some g ∧ g.buffers = [bm, data] ∧
      g.node = ⟨xs.length, xs.countP Option.isNone⟩ ∧ xs.length = out.rowCount ∧
      BuffersFit body.len 0 [bm, data] ∧ WordsAt body bm data xs ∧
      out.fields[i]? = some ⟨name, .duration u⟩ ∧ out.columns[i]? = some (.duration u xs) :=
  Proofs.Formats.Feather.V2.Temporal.Duration.Mixed.duration_at w read field

/-- A short Duration values descriptor defeats the entire record,
regardless of its validity mask or the other columns. -/
theorem short_duration (w : LayoutAt limits.ipc sch msg body) {prior i : Nat}
    {name : String} {u : Duration.TimeUnit} {g : MixedFlat.Group w.batch.rowCount} {bm data : Buffer}
    (field : w.fields[i]? = some ⟨name, .duration u⟩) (group : w.assignment.groups[i]? = some g)
    (pair : g.buffers = [bm, data]) (short : data.length < 8 * w.batch.rowCount) :
    ¬ ∃ out, readRecord limits sch msg body prior = .ok out :=
  Proofs.Formats.Feather.V2.Temporal.Duration.Mixed.short_duration w field group pair short

end Silmaril.Formats.Feather.V2.Temporal.Duration.Mixed
