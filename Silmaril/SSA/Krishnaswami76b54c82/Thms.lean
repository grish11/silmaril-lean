module

public import Silmaril.SSA.KrishnaswamiF590ad4c.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Comparison.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Std.UnifHalves.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdStepLem.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4KCopy.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4KFirst.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4KGiven.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4KMergeA.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4KMergeB.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4KMoveHyp.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4KRetA.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4KRetB.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4KRetC.Thms

/-!
# Neel Krishnaswami's SSA-v2 through `76b54c82`

`SSA.V76b54c82.SC.Pool.fwdMoveOk` matches guarded moves with a
prediction link. The standard backward stages are proved.
`SSA.V76b54c82.SC.Std.unif_std_of_run` requires forward progress.
Krishnaswami reports counterexamples to general `S4KeepOk`.

The [edition guide](../../../docs/ssa/ssa-v2/krishnaswami-76b54c82.md)
lists the remaining premises and Silmaril's comparisons.
-/
