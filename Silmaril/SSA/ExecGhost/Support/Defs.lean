module

public import Silmaril.SSA.ExecGhost.Pools.Thms
public import Silmaril.SSA.Krishnaswami.Tree.Bisim.Thms

/-! # Nonempty observation sorts for structural erasure in *ssa-v2* -/

@[expose] public section

namespace SSA.ExecGhost

/-- Only observation kinds need an inhabitant. An ordinary action can
have an empty result type. This condition also excludes vacuous branches
in a structural comparison of trees away from the actual run. -/
def InhabitedObs {S : ActSig.{0}} (p : S.Kind → Kind) : Prop :=
  ∀ k, p k = .observe → Nonempty (S.Ret k)

end SSA.ExecGhost
