module

public import Silmaril.Formats.Feather.Lattice.Lossless.Temporal.Time.Legacy.Defs
public import Silmaril.Formats.Feather.Lattice.Lossless.Temporal.Time.Thms
import Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Temporal.Time.Legacy.Columns
import Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Temporal.Time.Legacy.Agreement

/-! Lossless V1 Time32 agreement with independently witnessed mixed V2
files. V1 physical membership permits invalid present words. The Scan
requires signed ticks in [0, unitsPerDay) in the original unit. -/

public section

namespace Silmaril.Formats.Feather.Lattice.Lossless.Temporal.Time.Legacy

open V1.Physical (PhysicalColumn)
open V2.Temporal.Time (TimeUnit)
open V2.Temporal.Time.Mixed
open V2.Temporal.Date64.Mixed.Dispatch (Limits)

variable {input : KBytes} {framing : V1.LegacyFraming input} {table : V1.Table}
  {cells : List V1.Physical.Cells} {cols : List PhysicalColumn}

/-- The independent Time tag suffices to recover the exact signed, masked
words and name at this position, even in files outside the shared profile. -/
theorem time_at (w : V1.Physical.Wire framing table cells cols)
    (i : Fin table.columns.length) {code : Nat}
    (tag : cells[i.val]?.map V1.Physical.Cells.kind = some (.temporal (.time code))) :
    let c := table.columns[i]
    let xs := words input c.values table.numRows
    V1.Physical.readFile framing = .ok cols ∧
      ∃ u : TimeUnit, (u = .second ∨ u = .millisecond) ∧ u.code = code ∧
        ∃ col, cols[i.val]? = some col ∧ Binds col (⟨c.name, .time u⟩, .time u (ticks xs)) :=
  Proofs.Formats.Feather.Lattice.Lossless.Temporal.Time.Legacy.time_at w i tag

/-- Checking the present INT32 words is exactly the IPC Time validity condition. -/
theorem inRange_iff (u : TimeUnit) (xs : List (Option Int32)) :
    inRange u xs = true ↔ V2.Temporal.Time.Valid u (ticks xs) :=
  Proofs.Formats.Feather.Lattice.Lossless.Temporal.Time.Legacy.inRange_iff u xs

/-- An admitted binding checks the original words at every Time ordinal. -/
theorem checked_at (w : V1.Physical.Wire framing table cells cols)
    {ps : List (Field × Raw)} (bind : List.Forall₂ Binds cols ps) (valid : (batch table.numRows ps).valid)
    (i : Fin table.columns.length) {code : Nat}
    (tag : cells[i.val]?.map V1.Physical.Cells.kind = some (.temporal (.time code))) :
    let c := table.columns[i]
    let xs := words input c.values table.numRows
    ∃ u : TimeUnit, (u = .second ∨ u = .millisecond) ∧ u.code = code ∧
      ps[i.val]? = some (⟨c.name, .time u⟩, .time u (ticks xs)) ∧ inRange u xs = true :=
  Proofs.Formats.Feather.Lattice.Lossless.Temporal.Time.Legacy.checked_at w bind valid i tag

variable {ps : List (Field × Raw)}

/-- The physical columns determine the positional binding uniquely. -/
theorem observed_iff (bind : List.Forall₂ Binds cols ps) (n : Nat) (x : Observation) :
    Observed n cols x ↔ Represents (ps.map Prod.fst) [batch n ps] x :=
  Proofs.Formats.Feather.Lattice.Lossless.Temporal.Time.Legacy.observed_iff bind n x

/-- Physical readback is unconditional on the tick range. There is a unique
logical Scan exactly when all present Time slots are valid. -/
theorem read_iff (w : V1.Physical.Wire framing table cells cols)
    (bind : List.Forall₂ Binds cols ps) :
    V1.Physical.readFile framing = .ok cols ∧
      ((∃! x, Observed table.numRows cols x) ↔ (batch table.numRows ps).valid) :=
  Proofs.Formats.Feather.Lattice.Lossless.Temporal.Time.Legacy.read_iff w bind

/-- Both original files read and share one Scan exactly when the semantic
and resource checks pass and ordered fields, height and nullable slots agree.
The V2 read retains all batch cuts by `Time.read_native`. -/
theorem common_iff {limits : Limits} {data : KBytes} {ix : File.Index} {es : List Dispatch.Entry}
    (w : V1.Physical.Wire framing table cells cols) (bind : List.Forall₂ Binds cols ps)
    (v : Dispatch.FileAt limits data ix es) :
    let fs := ps.map Prod.fst
    let one := batch table.numRows ps
    let many := es.map Dispatch.Entry.batch
    (V1.Physical.readFile framing = .ok cols ∧
      ∃ out x, Dispatch.read limits data = .ok out ∧ Observed table.numRows cols x ∧ Native out x) ↔
      one.valid ∧ Admitted limits data ix es ∧ fs = ix.fields ∧ table.numRows = height many ∧
        flat fs [one] = flat fs many :=
  Proofs.Formats.Feather.Lattice.Lossless.Temporal.Time.Legacy.common_iff w bind v

end Silmaril.Formats.Feather.Lattice.Lossless.Temporal.Time.Legacy
