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
  simp [project]

/-- Epoch millis projection preserves the millisecond value. -/
theorem projectEpochMillis_value (ms : Int) :
    (projectEpochMillis ms).ticks = ms * 1000000 := by
  simp [projectEpochMillis]

/-- UTC component projection does not need a local offset. -/
theorem projectComponents_utc_no_local_offset (dt : DatetimeComponents)
    (h : dt.utc = true) (s1 s2 : DatetimeStrategy) :
    projectComponents dt s1 = projectComponents dt s2 := by
  simp [projectComponents, h]

/-- The civil date conversion adds 1 to the VL 0-indexed month. -/
theorem DatetimeComponents.toCivilDate_month (dt : DatetimeComponents) :
    dt.toCivilDate.month = dt.month.val + 1 := by
  simp [DatetimeComponents.toCivilDate]

end Silmaril.Formats.VegaLite.Datetime
