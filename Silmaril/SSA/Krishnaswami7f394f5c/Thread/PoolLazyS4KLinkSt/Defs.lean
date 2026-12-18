module

public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBack.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KLinkSt
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] {β : Type u}

noncomputable def fmapDiff (m m' : FMap 𝔸 β) : Finset 𝔸 := by
  classical
  exact (m.dom ∪ m'.dom).filter fun a => m'.val a ≠ m.val a

end

end SSA.V7f394f5c.SC.Pool
