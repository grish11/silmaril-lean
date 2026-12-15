module

public import Silmaril.Formats.Feather.V2.Temporal.Duration.Defs
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Duration.Schema
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Duration.Inversion
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Duration.Record

/-! Exact acceptance for delimited little-endian IPC V5 Schema and
uncompressed RecordBatch messages with one nullable Duration field.
The [type binding](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/cpp/src/arrow/ipc/metadata_internal.cc#L331-L335)
retains the unit. No file framing or other logical type is inferred. -/

public section

namespace Silmaril.Formats.Feather.V2.Temporal.Duration

/-- Omission and an explicit 1 both mean milliseconds. Seconds require 0. -/
theorem normalize_iff (unit : Option Nat) (u : TimeUnit) :
    normalize unit = .ok u ↔ unit.getD 1 = u.code :=
  Proofs.Formats.Feather.V2.Temporal.Duration.normalize_iff unit u

variable {ipc : Arrow.Limits} {sch msg body : KBytes} {f : Field} {xs : Counts}

/-- Recover the sole nullable Duration field, including its original tag and optional unit slot. -/
theorem schema_iff : readSchema ipc sch = .ok f ↔ SchemaMessage ipc sch f :=
  Proofs.Formats.Feather.V2.Temporal.Duration.schema_iff

/-- Every present signed word is admissible. Every masked word must still fit. -/
theorem slot_iff {bitmap data : KBytes} {i : Nat} {x : Option Int64} :
    readSlot bitmap data i = .ok x ↔ Date64.Slot bitmap data i x :=
  Proofs.Formats.Feather.V2.Temporal.Duration.slot_iff

/-- Reuse the physical layout with its ordered descriptors and exact null count. -/
theorem read_body (w : RecordAt ipc msg body xs) :
    readBody ipc (Date64.record xs w.bitmap w.data) body = .ok xs :=
  Proofs.Formats.Feather.V2.Temporal.Duration.read_body w

variable {limits : Arrow.ObservationLimits} {prior : Nat}

/-- Exact native output is equivalent to independent schema and record
witnesses plus the cumulative budgets. No value predicate is needed. -/
theorem read_iff :
    readRecord limits sch msg body prior = .ok ⟨f, xs⟩ ↔
      SchemaMessage limits.ipc sch f ∧ Nonempty (RecordAt limits.ipc msg body xs) ∧
      prior + xs.length ≤ limits.totalRows ∧ prior + xs.length ≤ limits.totalCells :=
  Proofs.Formats.Feather.V2.Temporal.Duration.read_iff

/-- Given the original bytes, a short budget rules out every possible result. -/
theorem accepted_iff (schema : SchemaMessage limits.ipc sch f) (w : RecordAt limits.ipc msg body xs) :
    (∃ r, readRecord limits sch msg body prior = .ok r) ↔
      prior + xs.length ≤ limits.totalRows ∧ prior + xs.length ≤ limits.totalCells :=
  Proofs.Formats.Feather.V2.Temporal.Duration.accepted_iff schema w

end Silmaril.Formats.Feather.V2.Temporal.Duration
