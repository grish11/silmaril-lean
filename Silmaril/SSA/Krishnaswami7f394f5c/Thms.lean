module

public import Silmaril.SSA.Krishnaswami76b54c82.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Comparison.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.RA.Adequacy.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.RA.AdequacyRuns.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.RA.SafetyRunsErase.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.RA.SafetyRunsTotCl.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Std.ClosedBelow.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Std.DetConv.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Std.DetOrder.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Std.EffOrderForkRuns.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Std.EqPoolHolesRuns.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Std.EqPoolThrSeg.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Std.SoundRunsOrderLaws.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Std.SoundRunsOrderOfLaws.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Std.TotBelow.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Std.TotCl.Thms

/-!
# Neel Krishnaswami's SSA-v2 through `7f394f5c`

The new move record ties predictions to the names of the move label.
Together with ranked shares and the cut invariant this discharges all
sixteen leaves of guarded stage preservation. `SC.Std.unif_std` proves
uniformity for the standard SC equality on runs. The SC and RA
run soundness results use that same equality. `SC.Std.unif_std_seg`
also proves uniformity of the standard thread-by-thread equality. See the
[edition guide](../../../docs/ssa/ssa-v2/krishnaswami-7f394f5c.md).
-/
