module

public import Silmaril.SSA.HeapLocal.Restriction.Thms
public import Silmaril.SSA.HeapLocal.Store.Defs
public import Silmaril.SSA.Krishnaswami.Model.HeapMachine.Thms

/-! # Outcomes in Neel Krishnaswami's heap slice, §4.1 and §4.5 -/

@[expose] public section

namespace Silmaril.SSA.HeapLocal

open _root_.SSA _root_.SSA.Nom HeapSlice
variable {A H : Type} [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H]

/-- Every public cell of the final footprint must already belong to the initial heap.
In partial mode every fibre also has one undefined outcome. -/
inductive Outcome (b : Bool) (X : Family A H) (h : H) : Out A X → Prop
  | success (B : Finset A) (x : X) : domain A (X.fp x) \ B ⊆ domain A h → Outcome b X h (Out.ok B x)
  | failure : b = true → Outcome b X h Out.fail

/-- A computation carries its own initial heap. -/
@[ext] structure Local (b : Bool) (X : Family A H) where
  heap : H
  run : Out A X
  valid : Outcome b X heap run

theorem dom_support (X : Family A H) (x : X) : domain A (X.fp x) ⊆ supp (𝔸 := A) x :=
  (Store.dom_subset_supp _).trans (supp_map_subset X.fp X.fp_smul x)

end Silmaril.SSA.HeapLocal
