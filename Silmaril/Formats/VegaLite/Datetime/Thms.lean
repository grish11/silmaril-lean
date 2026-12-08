module

import Silmaril.Formats.VegaLite.Datetime.Defs

/-! # VegaLite datetime bridge properties

Structural properties of the temporal bridge connecting VL datetime
representations to the existing `DatetimeInterop` / `Numeric.Timestamp`
formalization.
-/

namespace Silmaril.Formats.VegaLite.Datetime

open Silmaril.Formats.DatetimeInterop (Nanoseconds)

/-- Epoch millis projection is total (never fails). -/
theorem project_epochMillis_ok (ms : Int) (s : DatetimeStrategy) :
    (project (.epochMillis ms) s).isOk = true := by
  simp [project, Except.isOk, Except.toBool]

/-- Epoch millis projection preserves the millisecond value. -/
theorem projectEpochMillis_value (ms : Int) :
    (projectEpochMillis ms).ticks = ms * 1000000 := by
  simp [projectEpochMillis]

/-- The civil date conversion adds 1 to the VL 0-indexed month. -/
theorem DatetimeComponents.toCivilDate_month (dt : DatetimeComponents) :
    dt.toCivilDate.month = dt.month.val + 1 := by
  simp [DatetimeComponents.toCivilDate]

/-- Pre-epoch fractional decomposition: `ticksToComponents` on a
negative timestamp (1969-12-31T23:30:00Z = -1800 seconds from epoch)
produces a valid result. Lean's `Int.emod` is Euclidean for positive
divisors (remainder is non-negative), so negative timestamps correctly
borrow a day when needed. -/
theorem ticksToComponents_preEpoch :
    let ticks : Nanoseconds := ⟨-1800000000000⟩  -- -1800 seconds
    let result := ticksToComponents ticks
    result.hours.val = 23 ∧ result.minutes.val = 30 ∧ result.seconds.val = 0 := by
  simp [ticksToComponents]

/-- Pre-epoch with fractional milliseconds: 1969-12-31T23:59:59.500Z
(500 ms before epoch). Verifies millisecond extraction works with
negative nanosecond ticks. -/
theorem ticksToComponents_preEpochFractional :
    let ticks : Nanoseconds := ⟨-500000000⟩  -- -0.5 seconds
    let result := ticksToComponents ticks
    result.hours.val = 23 ∧ result.minutes.val = 59 ∧
    result.seconds.val = 59 ∧ result.milliseconds.val = 500 := by
  simp [ticksToComponents]

end Silmaril.Formats.VegaLite.Datetime
