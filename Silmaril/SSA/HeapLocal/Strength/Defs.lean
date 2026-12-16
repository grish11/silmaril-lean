module

public import Silmaril.SSA.HeapLocal.Monad.Thms

/-! # Pairing a footprint with restricted results, heap note §4.3 -/

@[expose] public section

namespace Silmaril.SSA.HeapLocal

open _root_.SSA _root_.SSA.Nom HeapSlice
variable {A H : Type} [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H]
  {X Y : Family A H} {b : Bool}

/-- A partial pairing. On the fresh representatives used by strength,
the footprints are always disjoint. -/
noncomputable def attach (x : X) (y : Y) : Out A (tensor X Y) :=
  if hd : Disjoint (domain A (X.fp x)) (domain A (Y.fp y)) then Out.ok ∅ (joint x y hd) else Out.fail

noncomputable def carry (p : tensor X (T b Y)) : Out A (tensor X Y) :=
  Out.bind p.snd.run (attach p.fst)

abbrev swap (X Y : Family A H) := (laws A H).swap X Y
noncomputable abbrev reassoc (X Y Z : Family A H) := (laws A H).reassoc X Y Z

end Silmaril.SSA.HeapLocal
