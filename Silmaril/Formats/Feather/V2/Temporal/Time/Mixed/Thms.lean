module

public import Silmaril.Formats.Feather.V2.Temporal.Time.Mixed.Defs
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Time.Mixed.Schema
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Time.Mixed.Groups
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Time.Mixed.Column
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Time.Mixed.Record

/-! Exact readback under independent membership for delimited uncompressed
little-endian IPC V5 records. All fields are nullable. Companions include
DATE32, DATE64, unzoned/UTC timestamp, INT32 and ordinary UTF8. No
converse from arbitrary mixed metadata or file framing is asserted. -/

public section

namespace Silmaril.Formats.Feather.V2.Temporal.Time.Mixed

open Arrow

/-- Lift a per-group law to the ordered results of any indexed column reader. -/
theorem mapGroups_iff {F C E X : Type} {rows : Nat} {nodes : List FieldNode} {counts : List Nat}
    {buffers : List Buffer} {layout : F → MixedFlat.Field} {fs : List F}
    (a : MixedFlat.Assignment rows (fs.map layout) nodes counts buffers)
    {read : Nat → F → MixedFlat.Group rows → Except E C} {P : F × MixedFlat.Group rows → X → Prop}
    {R : X → C → Prop} {xs : List X} {cs : List C}
    (wire : List.Forall₂ P (fs.zip a.groups) xs)
    (step : ∀ p ∈ fs.zip a.groups, ∀ i x, P p x → ∀ c, read i p.1 p.2 = .ok c ↔ R x c) :
    mapGroups layout fs a read = .ok cs ↔ List.Forall₂ R xs cs :=
  Proofs.Formats.Feather.V2.Temporal.Time.Mixed.mapGroups_iff a wire step

/-- The field vector fixes names and types in order, including the normalized Time unit and width. -/
theorem read_schema {s : KBytes} {ipc : Limits} {fs : List Field} (w : SchemaMessage ipc s fs) :
    readSchema ipc s = .ok fs :=
  Proofs.Formats.Feather.V2.Temporal.Time.Mixed.read_schema w

/-- Column readback at the original body offsets. -/
theorem column_iff {ipc : Limits} {body : KBytes} {rows : Nat}
    {g : MixedFlat.Group rows} {f : Field} {x : Raw}
    (w : Physical body g f x) (layout : g.field = f.layout)
    (ordered : BuffersFit body.len 0 g.buffers)
    (wf : body.wf = true) (align : body.len % 8 = 0) (size : body.len ≤ ipc.bodyBytes)
    (width : 0 < ipc.fields) (cap : rows ≤ ipc.rows) (i : Nat) (c : Column) :
    readColumn ipc body i f g = .ok c ↔ Observes x c :=
  Proofs.Formats.Feather.V2.Temporal.Time.Mixed.column_iff w layout ordered wf align size width cap i c

variable {limits : ObservationLimits} {sch msg body : KBytes}

/-- Exact ordered output with the original logical tags and cumulative budgets. -/
theorem read_iff (w : RecordAt limits.ipc sch msg body) (prior : Nat) (out : Result) :
    readRecord limits sch msg body prior = .ok out ↔
      prior + w.batch.rowCount ≤ limits.totalRows ∧
      w.fields.length * (prior + w.batch.rowCount) ≤ limits.totalCells ∧
      out.fields = w.fields ∧ out.rowCount = w.batch.rowCount ∧
      List.Forall₂ Observes w.values out.columns :=
  Proofs.Formats.Feather.V2.Temporal.Time.Mixed.read_iff w prior out

/-- Any present out-of-day Time or fractional DATE64 day rules out every result. -/
theorem accepted_iff (w : RecordAt limits.ipc sch msg body) (prior : Nat) :
    (∃ out, readRecord limits sch msg body prior = .ok out) ↔
      prior + w.batch.rowCount ≤ limits.totalRows ∧
      w.fields.length * (prior + w.batch.rowCount) ≤ limits.totalCells ∧
      ∀ x ∈ w.values, Valid x :=
  Proofs.Formats.Feather.V2.Temporal.Time.Mixed.accepted_iff w prior

/-- Recover the original bitmap, signed words, node and observed ticks at
any Time ordinal, even if another field has the same name. -/
theorem time_at (w : RecordAt limits.ipc sch msg body) {prior : Nat} {out : Result}
    (read : readRecord limits sch msg body prior = .ok out)
    {i : Nat} {name : String} {u : Time.TimeUnit} (field : w.fields[i]? = some ⟨name, .time u⟩) :
    ∃ g bm data xs, w.assignment.groups[i]? = some g ∧ g.buffers = [bm, data] ∧
      g.node = ⟨xs.length, xs.countP Option.isNone⟩ ∧ xs.length = out.rowCount ∧
      Time.BodyAt limits.ipc body u xs bm data ∧ Time.Valid u xs ∧
      out.fields[i]? = some ⟨name, .time u⟩ ∧ out.columns[i]? = some (.time u xs) :=
  Proofs.Formats.Feather.V2.Temporal.Time.Mixed.time_at w read field

end Silmaril.Formats.Feather.V2.Temporal.Time.Mixed
