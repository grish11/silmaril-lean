module

import tests.ssa.cumulative.RunClient
import Silmaril.SSA.Krishnaswami7f394f5c.Std.EqPoolThrSeg.Thms

/-! Use the same closed derivation with the standard thread-by-thread equality. -/

namespace SSA.SegmentClient

open RunSoundnessClient
open Designated.SC.Std (effSem)

private theorem noAcquire (b : Bool) : ¬ rules b .acquire1 := by
  rintro (h | h | h) <;> cases h

private theorem noTransfer : ¬ rules true .eqEffectReg ∧ ¬ rules true .eqEffectLab := by
  constructor <;> rintro (h | h | h) <;> cases h

private theorem det : rules true .det → (RunOrder.SC.Std.poolEq Nat).DetSound (effSem Nat) := by
  rintro (h | h | h) <;> cases h

private theorem closed : equation.Holds (RunOrder.SC.Std.poolEq Nat) :=
  V7f394f5c.SC.Std.CEq.sound_std_seg noAcquire noTransfer det (derives true)

end SSA.SegmentClient
