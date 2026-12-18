module

public import Silmaril.SSA.Krishnaswami7f394f5c.Std.UnifStd.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Std.EqPool.Thms
import Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Std.UnifStdSeg

/- Neel Krishnaswami · SSA-v2 · SC/Std/UnifStdSeg
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V7f394f5c.SC.Std

open _root_.SSA.RunOrder.SC.Std (poolEq)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- Uniformity for the standard SC equality using thread-by-thread safety.
The proof uses validity on runs, then supplies safety of both loops. -/
theorem unif_std_seg : (poolEq 𝔸).Unif :=
  proof_unif_std_seg

end SSA.V7f394f5c.SC.Std
