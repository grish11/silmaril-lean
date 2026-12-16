module

public import Silmaril.SSA.HeapOwnership.Defs
import Silmaril.Proofs.SSA.HeapOwnership.Write

/-!
# When A5 needs ownership

New proofs of the counterexamples in Neel Krishnaswami's *ssa-v2*.
See `NOTICES/KrishnaswamiSSA`. All comparisons use the original
thread machine and its nominal process observations.
-/

public section

namespace SSA.HeapOwnership

open Nom SepAlg SSA.Std Machine NonblockingPaths.Op

variable {A : Type} [DecidableEq A] [Infinite A] {l : A} {v w : Val A} {h : Heap A}

/-- With `w` in the frame, writing `w` exits with exactly the original part.
Writing a different value first has no exit, even with a different result. -/
theorem write_exit (hl : l ∉ h.dom) (hne : v ≠ w) (D : Finset A) :
    let E := stationary A (Heap.single l w)
    (model A).Mt.AExitsTo E D (writeT l w) h .unit ∅ .unit (Res.mk ∅ (PUnit.unit, h)) ∧
      ∀ N o, ¬ (model A).Mt.AExitsTo E D (writes l v w) h .unit N .unit o :=
  Proofs.write_exit hl hne D

/-- Eliminating the first write adds an observable exit at an unowned cell. -/
theorem write_not_refNom (hl : l ∉ h.dom) (hne : v ≠ w) (n : Finset A) :
    ¬ (model A).Mt.RefNom n (writeT l w) (writes l v w) h :=
  Proofs.write_not_refNom hl hne n

/-- For different values, the ownership hypothesis of `Std.agreeNom_write_write`
is necessary and sufficient under its original name bounds. -/
theorem write_agreeNom_iff (hne : v ≠ w) {n : Finset A} (hh : supp h ⊆ n) (hw : supp w ⊆ n) :
    (model A).Mt.AgreeNom n (writes l v w) (writeT l w) h ↔ l ∈ h.dom :=
  Proofs.write_agreeNom_iff hne hh hw

end SSA.HeapOwnership
