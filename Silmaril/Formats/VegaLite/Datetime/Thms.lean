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

end Silmaril.Formats.VegaLite.Datetime
