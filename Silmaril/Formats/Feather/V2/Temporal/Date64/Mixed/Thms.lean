module

public import Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed.Defs
public import Silmaril.Formats.Feather.V2.Temporal.Date64.Thms
public import Silmaril.Formats.Feather.V2.Temporal.Metadata.Date64.Mixed.Thms
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Date64.Mixed.Record

/-! Exact results under independent physical membership. No converse
from arbitrary accepted metadata or file framing is asserted. -/

public section

namespace Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed

open Arrow

variable {limits : ObservationLimits} {sch msg body : KBytes}

/-- Keep the logical schema, record length and position of every typed column.
At MILLISECOND positions, `Date64.recover` recovers the signed words or nulls
from the civil dates in `Observes.millis`. -/
theorem read_iff (w : RecordAt limits.ipc sch msg body) (prior : Nat) (out : Result) :
    readRecord limits sch msg body prior = .ok out ↔
      prior + w.batch.rowCount ≤ limits.totalRows ∧
      w.fields.length * (prior + w.batch.rowCount) ≤ limits.totalCells ∧
      out.schema = w.schema ∧ out.rowCount = w.batch.rowCount ∧
      List.Forall₂ Observes w.values out.columns :=
  Proofs.Formats.Feather.V2.Temporal.Date64.Mixed.read_iff w prior out

/-- Even one fractional present day excludes every result. Other columns
and masked words impose no additional day-alignment obligations. -/
theorem accepted_iff (w : RecordAt limits.ipc sch msg body) (prior : Nat) :
    (∃ out, readRecord limits sch msg body prior = .ok out) ↔
      prior + w.batch.rowCount ≤ limits.totalRows ∧
      w.fields.length * (prior + w.batch.rowCount) ≤ limits.totalCells ∧ Aligned w.values :=
  Proofs.Formats.Feather.V2.Temporal.Date64.Mixed.accepted_iff w prior

end Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed
