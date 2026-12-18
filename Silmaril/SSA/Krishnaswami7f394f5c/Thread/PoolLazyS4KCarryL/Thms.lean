module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KCarry.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KChReal.Thms
import Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KCarryL

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KCarryL
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (markHeld)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]

theorem lsh_markHeld_join_nocell {H : Finset 𝔸} {e a b : Part 𝔸 W Fml} (h : Join e a b)
    (he : ∀ m ∈ H, e.2.2.1.val m = none) : Join e (markHeld H a) (markHeld H b) :=
  proof_lsh_markHeld_join_nocell h he

theorem s4LibShownOk {M : Machine 𝔸 S W} {own : W → Finset 𝔸} :
    S4LibShownOk (Y := Y) M sem own :=
  proof_s4LibShownOk

end

end SSA.V7f394f5c.SC.Pool
