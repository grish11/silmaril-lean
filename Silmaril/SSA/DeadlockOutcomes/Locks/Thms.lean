module

public import Silmaril.SSA.DeadlockOutcomes.Locks.Defs
import Silmaril.Proofs.SSA.DeadlockOutcomes.Locks.Mutex

/-!
# Two mutexes in Neel Krishnaswami’s SSA pool
-/

public section

universe u

namespace SSA.DeadlockOutcomes.Locks

open Nom

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {w : W} {locks : Bool → 𝔸} {tid : 𝔸}


/-- Both versions can return. Exactly the version with opposite acquisition
orders can block. Neither faults or diverges, for any base machine. -/
theorem after_fork (h : Function.Injective locks) (swap : Bool) :
    pool M (start locks tid swap) w = results swap w :=
  Proofs.after_fork h swap

end SSA.DeadlockOutcomes.Locks
