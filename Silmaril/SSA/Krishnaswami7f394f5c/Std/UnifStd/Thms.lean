module

public import Silmaril.SSA.Krishnaswami7f394f5c.Std.UnifHalves.Thms
import Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Std.UnifStd

/- Neel Krishnaswami · SSA-v2 · SC/Std/UnifStd
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Std

open Nom SepAlg _root_.SSA.Designated.Ref
open scoped Pointwise ProdAlg
open _root_.SSA.Designated.SC.Std (poolEqRuns)

section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- Uniformity for the designated SC heap equality on runs. The support,
validity and commuting-square hypotheses are internal to `Unif`. -/
theorem unif_std : (poolEqRuns 𝔸).Unif :=
  proof_unif_std

end

end SSA.V7f394f5c.SC.Std
