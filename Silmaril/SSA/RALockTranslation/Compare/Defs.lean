module

public import Silmaril.SSA.RALockTranslation.Partition.Thms
public import Silmaril.SSA.RALockTranslation.Growth.Thms

/-! Synchronized and unsynchronized reads on the same post-write store
of Neel Krishnaswami's RA machine. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A : Type} [DecidableEq A] [Infinite A]

/-- A single registered lock guarding x under view l. -/
def cellRegistry (l x : A) : Registry A Unit One where
  inv _ := cellInv x
  key _ := l
  sort _ := ()
  index _ := ()
  inj := one_inj (cellInv x) l

end SSA.RALockTranslation
