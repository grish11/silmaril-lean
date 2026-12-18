module

public import Silmaril.SSA.Krishnaswami7f394f5c.Std.UnifHalves.Thms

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

theorem proof_unif_std : (poolEqRuns 𝔸).Unif :=
  unif_std_of_keep fun _ _ _ _ _ _ _ _ _ _ _ _ => Pool.s4KeepOk

end

end SSA.V7f394f5c.SC.Std
