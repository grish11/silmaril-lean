module

public import Silmaril.Machine.PomsetRun.While.Defs

/-! # Boundaries between finite schedules -/

@[expose] public section

namespace Silmaril.Machine.PomsetRun.While.Infinite

/-- Position of the first action of round n. Silent actions still take a position. -/
def offset (len : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => offset len n + len n

end Silmaril.Machine.PomsetRun.While.Infinite
