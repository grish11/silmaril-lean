module

public import Silmaril.SSA.RALockTranslation.Move.Defs
import Silmaril.Proofs.SSA.RALockTranslation.Move

/-! Exact store and ownership effects of a view transfer in Neel
Krishnaswami's well-formed RA machine. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Machine

variable {A : Type} [DecidableEq A] [Infinite A]
  {l τ n x : A} {U T : View A} {H : Hist A (Val A)} {v : Val A}
  {w z : WStore A (Val A)}

/-- Take the temporary key outside any prescribed finite set. -/
theorem copyJoin_exists (hu : w.val.val τ = some (.view U)) (ht : w.val.val l = some (.view T))
    (D : Finset A) : ∃ n z, Disjoint {n} D ∧ CopyJoin τ l w n z :=
  Proofs.copyJoin_exists hu ht D

/-- The temporary view disappears. Only the destination changes.
All histories and all other keys survive literally. -/
theorem copyJoin_store (hu : w.val.val τ = some (.view U)) (ht : w.val.val l = some (.view T))
    (st : CopyJoin τ l w n z) :
    n ∉ supp (𝔸 := A) w.val ∧ z.val = w.val.put l (some (.view (T ⊔ U))) :=
  Proofs.copyJoin_store hu ht st

/-- A location current at the source becomes current at the
destination. Well-formedness rules out overshooting the last message. -/
theorem copyJoin_visible (hv : Visible w τ x H v) (ht : w.val.val l = some (.view T))
    (st : CopyJoin τ l w n z) : Visible z l x H v :=
  Proofs.copyJoin_visible hv ht st

/-- Move any separated subheap h, retaining the exact sender and
receiver keys and the same external frame in this execution. -/
theorem copyJoin_owned {h k j : Heap A} {p q u f : WStore A (Val A)}
    (sep : Disjoint h.dom k.dom) (hp : p ∈ scA τ (h.union k).val)
    (hq : q ∈ scA l j.val) (hj : Join p q u) (hf : Join u f w) (st : CopyJoin τ l w n z) :
    Join h j (h.union j) ∧ ∃ s ∈ star (scA τ k.val) (scA l (h.union j).val), Join s f z :=
  Proofs.copyJoin_owned sep hp hq hj hf st

end SSA.RALockTranslation
