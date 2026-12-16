module

public import Silmaril.SSA.ExecGhost.Code.Thms
public import Silmaril.SSA.ExecGhost.Parts.Thms
public import Silmaril.SSA.ExecGhost.Support.Thms

/-! # S12 with tokens in Neel Krishnaswami's closed pool -/

@[expose] public section

namespace SSA.ExecGhost

open Nom

variable {𝔸 W F X : Type} {S : ActSig} [DecidableEq 𝔸] [Infinite 𝔸]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  [NomSepAlg 𝔸 W] [Nominal 𝔸 F]

/-- Compare observations of a resource pool with a scheduler on just
the physical state. The source runs use Krishnaswami's actual tokens,
resource transfers, formulas and freshness checks. -/
structure Corresponds (M : Machine 𝔸 S W) (sem : F → Set (Part 𝔸 W F))
    (frame : Part 𝔸 W F) (D : Finset 𝔸) (main : 𝔸) (z : Pool.Cfg 𝔸 S W F X)
    (t : Thread 𝔸 S X) (w : W) : Prop where
  exits : ∀ o, M.withSched.ExitsTo (run (St.init t)) w o ↔ TokenExit M sem frame D z main o
  faults : M.withSched.Faults (run (St.init t)) w ↔ TokenFault M sem frame D z
  safe : ¬ M.withSched.Faults (run (St.init t)) w
  blocked : M.withSched.Blocked (run (St.init t)) w ↔ TokenBlock M sem frame D z main
  diverges : M.withSched.Diverges (run (St.init t)) w ↔ Pool.DivG M sem frame D z

end SSA.ExecGhost
