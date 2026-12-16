module

public import Silmaril.SSA.HeapLocal.Laws.Thms

/-! # The two evaluation orders of Neel Krishnaswami's heap note §4.4 -/

@[expose] public section

namespace Silmaril.SSA.HeapLocal

open _root_.SSA HeapSlice
variable {A H : Type} [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H]

noncomputable def parallel (b : Bool) (X Y : Family A H) :
    Hom (tensor (T b X) (T b Y)) (T b (tensor X Y)) :=
  (costrength b X (T b Y)).comp (extend (strength b X Y))

noncomputable def reverse (b : Bool) (X Y : Family A H) :
    Hom (tensor (T b X) (T b Y)) (T b (tensor X Y)) :=
  (strength b (T b X) Y).comp (extend (costrength b X Y))

end Silmaril.SSA.HeapLocal
