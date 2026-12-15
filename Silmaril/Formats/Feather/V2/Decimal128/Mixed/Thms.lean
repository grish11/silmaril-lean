module

public import Silmaril.Formats.Feather.V2.Decimal128.Mixed.Defs
import Silmaril.Proofs.Formats.Feather.V2.Decimal128.Mixed.Schema
import Silmaril.Proofs.Formats.Feather.V2.Decimal128.Mixed.Column
import Silmaril.Proofs.Formats.Feather.V2.Decimal128.Mixed.Record
import Silmaril.Proofs.Formats.Feather.V2.Decimal128.Mixed.Precision

/-! Exact readback under independent membership for delimited uncompressed
little-endian IPC V5 records. All fields are nullable. Companions include
Duration, Time, DATE32, DATE64, unzoned/UTC timestamp, INT32 and ordinary UTF8. No
converse from arbitrary mixed metadata or file framing is asserted. -/

public section

namespace Silmaril.Formats.Feather.V2.Decimal128.Mixed

open Arrow Temporal

/-- Keep positional names, parameters and companion types, even when names repeat. -/
theorem read_schema {s : KBytes} {ipc : Limits} {fs : List Field} (w : SchemaMessage ipc s fs) :
    readSchema ipc s = .ok fs :=
  Proofs.Formats.Feather.V2.Decimal128.Mixed.read_schema w

/-- Recover the raw parameters, normalized width and signed scale at the original field offset. -/
theorem parameters_at {ipc : Limits} {s : KBytes} {t : V1.FBTable}
    {fs : List Field} (w : SchemaAt ipc s t fs) {i : Nat} {name : String} {params : Decimal128.Parameters}
    (atPos : fs[i]? = some ⟨name, .decimal params⟩) :
    ∃ a : Decimal128.FieldAt s (w.first + 4 * i) ⟨name, params⟩,
      a.width.getD 128 = 128 ∧ (1 ≤ a.precision ∧ a.precision ≤ 38) ∧
      params.precision.toInt = (a.precision : Int) ∧
      params.scale.toInt = V1.FlatBuffers.signedValue 4 a.scale :=
  Proofs.Formats.Feather.V2.Decimal128.Mixed.parameters_at w atPos

/-- Column readback at the original body offsets. -/
theorem column_iff {ipc : Limits} {body : KBytes} {rows : Nat}
    {g : MixedFlat.Group rows} {f : Field} {x : Raw}
    (w : Physical body g f x) (layout : g.field = f.layout)
    (ordered : BuffersFit body.len 0 g.buffers)
    (wf : body.wf = true) (align : body.len % 8 = 0) (size : body.len ≤ ipc.bodyBytes)
    (width : 0 < ipc.fields) (cap : rows ≤ ipc.rows) (i : Nat) (c : Column) :
    readColumn ipc body i f g = .ok c ↔ Observes x c :=
  Proofs.Formats.Feather.V2.Decimal128.Mixed.column_iff w layout ordered wf align size width cap i c

variable {limits : ObservationLimits} {sch msg body : KBytes}

/-- Exact ordered output with the original logical tags and cumulative budgets. -/
theorem read_iff (w : RecordAt limits.ipc sch msg body) (prior : Nat) (out : Result) :
    readRecord limits sch msg body prior = .ok out ↔
      prior + w.batch.rowCount ≤ limits.totalRows ∧
      w.fields.length * (prior + w.batch.rowCount) ≤ limits.totalCells ∧
      out.fields = w.fields ∧ out.rowCount = w.batch.rowCount ∧
      List.Forall₂ Observes w.values out.columns :=
  Proofs.Formats.Feather.V2.Decimal128.Mixed.read_iff w prior out

/-- Physical readback places no precision restriction on coefficients. Companion validity is unchanged. -/
theorem accepted_iff (w : RecordAt limits.ipc sch msg body) (prior : Nat) :
    (∃ out, readRecord limits sch msg body prior = .ok out) ↔
      prior + w.batch.rowCount ≤ limits.totalRows ∧
      w.fields.length * (prior + w.batch.rowCount) ≤ limits.totalCells ∧
      ∀ x ∈ w.values, Valid x :=
  Proofs.Formats.Feather.V2.Decimal128.Mixed.accepted_iff w prior

/-- Even without any column witnesses, success on an independent layout
recovers the signed slots and proves full word storage even under nulls. -/
theorem decimal_at (w : LayoutAt limits.ipc sch msg body) {prior : Nat} {out : Result}
    (read : readRecord limits sch msg body prior = .ok out)
    {i : Nat} {name : String} {params : Decimal128.Parameters}
    (field : w.fields[i]? = some ⟨name, .decimal params⟩) :
    ∃ g bm data xs, w.assignment.groups[i]? = some g ∧ g.buffers = [bm, data] ∧
      g.node = ⟨xs.length, xs.countP Option.isNone⟩ ∧ xs.length = out.rowCount ∧
      BuffersFit body.len 0 [bm, data] ∧ WordsAt body bm data xs ∧
      out.fields[i]? = some ⟨name, .decimal params⟩ ∧ out.columns[i]? = some (.decimal params xs) :=
  Proofs.Formats.Feather.V2.Decimal128.Mixed.decimal_at w read field

/-- A short Decimal128 values descriptor defeats the entire record,
regardless of its validity mask or the other columns. -/
theorem short_decimal (w : LayoutAt limits.ipc sch msg body) {prior i : Nat}
    {name : String} {params : Decimal128.Parameters}
    {g : MixedFlat.Group w.batch.rowCount} {bm data : Buffer}
    (field : w.fields[i]? = some ⟨name, .decimal params⟩) (group : w.assignment.groups[i]? = some g)
    (pair : g.buffers = [bm, data]) (short : data.length < 16 * w.batch.rowCount) :
    ¬ ∃ out, readRecord limits sch msg body prior = .ok out :=
  Proofs.Formats.Feather.V2.Decimal128.Mixed.short_decimal w field group pair short

/-- Precision checking tests only present coefficients. Scale remains metadata.
The mathematical bound makes no claim about PyArrow full validation. -/
theorem checked_iff (w : RecordAt limits.ipc sch msg body) (prior : Nat) (out : Result) :
    readChecked limits sch msg body prior = .ok out ↔
      prior + w.batch.rowCount ≤ limits.totalRows ∧
      w.fields.length * (prior + w.batch.rowCount) ≤ limits.totalCells ∧
      out.fields = w.fields ∧ out.rowCount = w.batch.rowCount ∧
      List.Forall₂ Observes w.values out.columns ∧ ∀ x ∈ w.values, Fits x :=
  Proofs.Formats.Feather.V2.Decimal128.Mixed.checked_iff w prior out

/-- Checked acceptance separates companion validity from decimal precision. -/
theorem checked_accepted_iff (w : RecordAt limits.ipc sch msg body) (prior : Nat) :
    (∃ out, readChecked limits sch msg body prior = .ok out) ↔
      prior + w.batch.rowCount ≤ limits.totalRows ∧
      w.fields.length * (prior + w.batch.rowCount) ≤ limits.totalCells ∧
      (∀ x ∈ w.values, Valid x) ∧ (∀ x ∈ w.values, Fits x) :=
  Proofs.Formats.Feather.V2.Decimal128.Mixed.checked_accepted_iff w prior

/-- A precision defect leaves physical readback intact. The checked reader
reports the ordinal of the first defective field. -/
theorem precision_error (w : RecordAt limits.ipc sch msg body) {prior : Nat} {cs : List Column}
    (rows : prior + w.batch.rowCount ≤ limits.totalRows)
    (cells : w.fields.length * (prior + w.batch.rowCount) ≤ limits.totalCells)
    (obs : List.Forall₂ Observes w.values cs)
    {before tail : List Raw} {x : Raw} (split : w.values = before ++ x :: tail)
    (good : ∀ y ∈ before, Fits y) (bad : ¬ Fits x) :
    readRecord limits sch msg body prior = .ok ⟨w.fields, w.batch.rowCount, cs⟩ ∧
      readChecked limits sch msg body prior = .error (.precision before.length) :=
  Proofs.Formats.Feather.V2.Decimal128.Mixed.precision_error w rows cells obs split good bad

end Silmaril.Formats.Feather.V2.Decimal128.Mixed
