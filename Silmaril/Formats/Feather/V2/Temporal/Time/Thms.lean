module

public import Silmaril.Formats.Feather.V2.Temporal.Time.Defs
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Time.Schema
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Time.Inversion
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Time.Body
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Time.Record

/-! Exact acceptance for a delimited little-endian IPC V5 Schema
and uncompressed RecordBatch with one nullable Time field. Range
checking follows Arrow's [full array validation](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/cpp/src/arrow/array/validate.cc#L212-L266).
File framing, compressed buffers and mixed schemas are outside this slice. -/

public section

namespace Silmaril.Formats.Feather.V2.Temporal.Time

/-- Both IDL defaults apply independently. MICROSECOND and NANOSECOND
require a stored 64. SECOND requires a stored zero. -/
theorem normalize_iff (unit bits : Option Nat) (u : TimeUnit) :
    normalize unit bits = .ok u ↔ unit.getD 1 = u.code ∧ bits.getD 32 = 8 * byteWidth u :=
  Proofs.Formats.Feather.V2.Temporal.Time.normalize_iff unit bits u

variable {ipc : Arrow.Limits} {sch msg body : KBytes} {f : Field} {xs : Counts}

/-- Recover the sole field at position zero, including the Time table
and both optional scalar slots. This check is independent of the data. -/
theorem schema_iff : readSchema ipc sch = .ok f ↔ SchemaMessage ipc sch f :=
  Proofs.Formats.Feather.V2.Temporal.Time.schema_iff

/-- A masked slot still has its entire word, with no range restriction. -/
theorem slot_iff {u : TimeUnit} {bitmap data : KBytes} {i : Nat} {x : Option Int} :
    readSlot u bitmap data i = .ok x ↔ Slot u bitmap data i x ∧ ∀ t, x = some t → InDay u t :=
  Proofs.Formats.Feather.V2.Temporal.Time.slot_iff

/-- Original descriptor offsets, ordered signed counts and exact null count. -/
theorem body_iff {u : TimeUnit} {batch : Arrow.RecordBatch} :
    readBody ipc u batch body = .ok xs ↔
      ∃ bm buf, batch = record xs bm buf ∧ BodyAt ipc body u xs bm buf ∧ Valid u xs :=
  Proofs.Formats.Feather.V2.Temporal.Time.body_iff

variable {limits : Arrow.ObservationLimits} {prior : Nat}

/-- Native success and the independently specified bytes, budgets and
present-slot range are equivalent at the original field and counts. -/
theorem read_iff :
    readRecord limits sch msg body prior = .ok ⟨f, xs⟩ ↔
      SchemaMessage limits.ipc sch f ∧ Nonempty (RecordAt limits.ipc msg body f.unit xs) ∧
      prior + xs.length ≤ limits.totalRows ∧ prior + xs.length ≤ limits.totalCells ∧ Valid f.unit xs :=
  Proofs.Formats.Feather.V2.Temporal.Time.read_iff

/-- Within the physical profile, even one negative or end-of-day
present count rules out every possible result. -/
theorem accepted_iff (schema : SchemaMessage limits.ipc sch f)
    (w : RecordAt limits.ipc msg body f.unit xs) :
    (∃ r, readRecord limits sch msg body prior = .ok r) ↔
      prior + xs.length ≤ limits.totalRows ∧ prior + xs.length ≤ limits.totalCells ∧ Valid f.unit xs :=
  Proofs.Formats.Feather.V2.Temporal.Time.accepted_iff schema w

end Silmaril.Formats.Feather.V2.Temporal.Time
