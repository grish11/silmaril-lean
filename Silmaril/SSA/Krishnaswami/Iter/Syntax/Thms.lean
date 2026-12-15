module

public import Silmaril.SSA.Krishnaswami.Iter.Syntax.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Iter.Syntax

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Iter/Syntax.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

variable {S : Sig}

/-- Subsumption to effect `pure` is the identity. -/
@[simp]
theorem Tm.up_pure : {Γ : Ctx S} → {A : S.Ty} → (v : Tm S .pure Γ A) →
    (v.up : Tm S .pure Γ A) = v :=
  @Tm.Proofs.up_pure S

end SSA
