module

public import Silmaril.Formats.Feather.V2.Decimal128.Defs
import Silmaril.Proofs.Formats.Feather.V2.Decimal128.Schema
import Silmaril.Proofs.Formats.Feather.V2.Decimal128.Inversion
import Silmaril.Proofs.Formats.Feather.V2.Decimal128.Record

/-! Bounded, uncompressed, one-field IPC V5 records.
[Decimal128](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/cpp/src/arrow/type.h#L1102-L1135)
specifies precision 1–38 and a signed scale. The checked reader applies
the mathematical digit bound to present coefficients, including the
signed minimum. Physical decoding does not check that bound. PyArrow
26.0.1 full validation accepts the signed minimum at precision 38.
The checked law makes no equivalence claim with that validator. -/

public section

namespace Silmaril.Formats.Feather.V2.Decimal128

/-- Omission and explicit 128 agree. Other widths are outside this profile. -/
theorem normalize_iff (p scale : Nat) (width : Option Nat) (params : Parameters) :
    normalize p scale width = .ok params ↔ ParametersAt p scale width params :=
  Proofs.Formats.Feather.V2.Decimal128.normalize_iff p scale width params

/-- Neither scalar loses information. Precision is positive and
scale recovers the signed interpretation of the original four-byte word. -/
theorem parameters_exact {s : KBytes} {i : Nat} {f : Field} (w : FieldAt s i f) :
    f.params.precision.toInt = (w.precision : Int) ∧
      f.params.scale.toInt = V1.FlatBuffers.signedValue 4 w.scale :=
  Proofs.Formats.Feather.V2.Decimal128.parameters_exact w

variable {ipc : Arrow.Limits} {sch msg body : KBytes} {f : Field} {xs : Coefficients}

/-- Recover the sole nullable Decimal128 field, raw parameters and optional width slot. -/
theorem schema_iff : readSchema ipc sch = .ok f ↔ SchemaMessage ipc sch f :=
  Proofs.Formats.Feather.V2.Decimal128.schema_iff

/-- Every present signed word is admissible. Every masked word must still fit. -/
theorem slot_iff {bitmap data : KBytes} {i : Nat} {x : Option Int} :
    readSlot bitmap data i = .ok x ↔ Slot bitmap data i x :=
  Proofs.Formats.Feather.V2.Decimal128.slot_iff

theorem slot_range {bitmap data : KBytes} {i : Nat} {n : Int} (w : Slot bitmap data i (some n)) :
    -(2^127) ≤ n ∧ n < 2^127 :=
  Proofs.Formats.Feather.V2.Decimal128.slot_range w

/-- Reuse the physical layout with its ordered descriptors and exact null count. -/
theorem read_body (w : RecordAt ipc msg body xs) :
    readBody ipc (record xs w.bitmap w.data) body = .ok xs :=
  Proofs.Formats.Feather.V2.Decimal128.read_body w

variable {limits : Arrow.ObservationLimits} {prior : Nat}

/-- Exact native output is equivalent to independent schema and record
witnesses plus the cumulative budgets. No value predicate is needed. -/
theorem read_iff :
    readRecord limits sch msg body prior = .ok ⟨f, xs⟩ ↔
      SchemaMessage limits.ipc sch f ∧ Nonempty (RecordAt limits.ipc msg body xs) ∧
      prior + xs.length ≤ limits.totalRows ∧ prior + xs.length ≤ limits.totalCells :=
  Proofs.Formats.Feather.V2.Decimal128.read_iff

/-- Given the original bytes, a short budget rules out every possible result. -/
theorem accepted_iff (schema : SchemaMessage limits.ipc sch f) (w : RecordAt limits.ipc msg body xs) :
    (∃ r, readRecord limits sch msg body prior = .ok r) ↔
      prior + xs.length ≤ limits.totalRows ∧ prior + xs.length ≤ limits.totalCells :=
  Proofs.Formats.Feather.V2.Decimal128.accepted_iff schema w

/-- Even if the final slot is null, its full sixteen bytes are required. -/
theorem short_values {rows nulls : Nat} {bm data : Arrow.Buffer}
    (m : Temporal.Metadata.BatchAt limits.ipc msg
      ⟨rows, [⟨rows, nulls⟩], [bm, data]⟩ body.len) (short : data.length < 16 * rows) :
    ¬ ∃ r, readRecord limits sch msg body prior = .ok r :=
  Proofs.Formats.Feather.V2.Decimal128.short_values m short

/-- Full precision checking adds only a bound on present coefficients. -/
theorem checked_iff :
    readChecked limits sch msg body prior = .ok ⟨f, xs⟩ ↔
      SchemaMessage limits.ipc sch f ∧ Nonempty (RecordAt limits.ipc msg body xs) ∧
      prior + xs.length ≤ limits.totalRows ∧ prior + xs.length ≤ limits.totalCells ∧
      FitsPrecision f.params xs :=
  Proofs.Formats.Feather.V2.Decimal128.checked_iff

/-- A structurally valid, in-budget record can still fail precision checking. -/
theorem precision_error (schema : SchemaMessage limits.ipc sch f) (w : RecordAt limits.ipc msg body xs)
    (rows : prior + xs.length ≤ limits.totalRows) (cells : prior + xs.length ≤ limits.totalCells)
    (bad : ¬ FitsPrecision f.params xs) :
    readChecked limits sch msg body prior = .error .precision :=
  Proofs.Formats.Feather.V2.Decimal128.precision_error schema w rows cells bad

end Silmaril.Formats.Feather.V2.Decimal128
