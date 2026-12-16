module

public import Silmaril.SSA.RALockTranslation.Handoff.Thms
import Silmaril.Proofs.SSA.RALockTranslation.Partition

/-! Ownership at both sides of a lock handoff, with a fixed external frame.
Uses Neel Krishnaswami's RA locality, SC.split and SC.sync. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Machine

variable {A V : Type} [DecidableEq A] [Infinite A] [Nominal A V]
  {l n ρ : A} {σ κ : A → Option V} {w w' p q f u : WStore A V} {B : Finset A}

/-- A real release fork partitions the owned histories while retaining
the identical frame and the actual fresh name. -/
theorem fork_owned (hp : p ∈ scA l (hunion σ κ)) (sep : ∀ y, σ y = none ∨ κ y = none)
    (hj : Join p f w) (hs : (raW A V).Step (Tree.op ⟨RKind.fork, l⟩) w B (Tree.ret n) w') :
    ∃ z ∈ star (scA n σ) (scA l κ), Join z f w' :=
  Proofs.fork_owned hp sep hj hs

/-- Joining two exact owners makes the union current, on the part alone.
No requirement that either input view is current for its peer's cells. -/
theorem join_owned (hp : p ∈ scA ρ σ) (hq : q ∈ scA l κ) (hj : Join p q u) (hf : Join u f w)
    (hs : (raW A V).Step (Tree.op ⟨RKind.join, (l, ρ)⟩) w B (Tree.ret ()) w') :
    ∃ z ∈ scA l (hunion σ κ), Join z f w' :=
  Proofs.join_owned hp hq hj hf hs

/-- Framed transfer of a resource satisfying the registered invariant.
The outgoing thread keeps its heap at n. The incoming thread owns its
private heap plus that very guarded heap, both current at the lock key. -/
theorem handoff_owned {Srt L : Type} {El : Srt → Type} [∀ i, Nominal A (El i)] [DecidableEq L]
    {g : Registry A L El} {i : L} {F : Finset L} {σ η κ : Heap A}
    {p q f u w : WStore A (Val A)} {z : WStore A (Val A) × Free L}
    (hp : p ∈ scA (g.key i) (σ.union κ).val) (sep : Disjoint σ.dom κ.dom)
    (hk : κ ∈ guard (g.inv i)) (hq : q ∈ scA ρ η.val) (hj : Join p q u) (hf : Join u f w)
    (st : Handoff g i ρ w F n z) :
    Join η κ (η.union κ) ∧ ∃ mid sender lock rest whole receiver out,
      (raW A (Val A)).Step (Tree.op ⟨RKind.fork, g.key i⟩) w {n} (Tree.ret n) mid ∧
      sender ∈ scA n σ.val ∧ lock ∈ scA (g.key i) κ.val ∧ lock ∈ g.locks.R i ∧
      Join lock q rest ∧ Join sender rest whole ∧ Join whole f mid ∧
      (raW A (Val A)).Step (Tree.op ⟨RKind.join, (g.key i, ρ)⟩) mid ∅ (Tree.ret ()) z.1 ∧
      receiver ∈ scA (g.key i) (η.union κ).val ∧ Join sender receiver out ∧ Join out f z.1 :=
  Proofs.handoff_owned hp sep hk hq hj hf st

end SSA.RALockTranslation
