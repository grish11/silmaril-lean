module

public import Silmaril.SSA.RALockTranslation.Handoff.Defs
import Silmaril.Proofs.SSA.RALockTranslation.Handoff

/-! Handoff between successive owners of Neel Krishnaswami's named lock.
The four operations are individual original machine steps. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples

variable {A Srt L : Type} [DecidableEq A] [Infinite A]
  {El : Srt → Type} [∀ i, Nominal A (El i)] [DecidableEq L]
  {g : Registry A L El} {i : L} {ρ n x : A} {U T : View A} {H : Hist A (Val A)}
  {v b : Val A} {F : Finset L} {B : Finset A} {w : WStore A (Val A)}
  {z z' : WStore A (Val A) × Free L}

/-- Global transfer has exactly the fork and join memory effects. -/
theorem handoff_iff :
    Handoff g i ρ w F n z ↔ z.2 = Free.some (F.erase i) ∧ ∃ p,
      (raW A (Val A)).Step (Tree.op ⟨RKind.fork, g.key i⟩) w {n} (Tree.ret n) p ∧
      (raW A (Val A)).Step (Tree.op ⟨RKind.join, (g.key i, ρ)⟩) p ∅ (Tree.ret ()) z.1 :=
  Proofs.handoff_iff

/-- An adjacent handoff exists for distinct present views. This statement
is about operations, without a scheduler or an assertion of ownership. -/
theorem handoff_exists (hn : g.key i ≠ ρ) (hu : w.val.val (g.key i) = some (.view U))
    (ht : w.val.val ρ = some (.view T)) : ∃ n z, Handoff g i ρ w F n z :=
  Proofs.handoff_exists hn hu ht

/-- Exact store equation. The former owner has a copy at n, the new owner
has the maximum at the lock, and ρ is consumed. No history is reset. -/
theorem handoff_store (hu : w.val.val (g.key i) = some (.view U))
    (ht : w.val.val ρ = some (.view T)) (st : Handoff g i ρ w F n z) :
    z.2 = Free.some (F.erase i) ∧ n ∉ supp (𝔸 := A) w.val ∧ g.key i ≠ ρ ∧
      z.1.val = ((w.val.put n (some (.view U))).put ρ none).put (g.key i) (some (.view (U ⊔ T))) :=
  Proofs.handoff_store hu ht st

/-- Transfer the whole current history to the new owner, even from a stale view. -/
theorem handoff_visible (hv : Visible w (g.key i) x H v) (ht : w.val.val ρ = some (.view T))
    (st : Handoff g i ρ w F n z) : Visible z.1 (g.key i) x H v :=
  Proofs.handoff_visible hv ht st

/-- Exact set of next read replies in the global machine. -/
theorem visible_read_iff (hv : Visible w ρ x H v) :
    (∃ p, (lockMachine g.locks).Step (memOp El ⟨.read, (ρ, x)⟩)
      (w, Free.some F) B (Tree.ret b) p) ↔ B = ∅ ∧ b = v :=
  Proofs.visible_read_iff hv

/-- A read by the next owner is enabled and has precisely the released payload.
The hypothesis on the old view follows from ownership via visible_in_frame. -/
theorem handoff_read (hv : Visible w (g.key i) x H v) (ht : w.val.val ρ = some (.view T))
    (st : Handoff g i ρ w F n z) :
    (∃ z', (lockMachine g.locks).Step (memOp El ⟨.read, (g.key i, x)⟩) z B (Tree.ret b) z') ↔
      B = ∅ ∧ b = v :=
  Proofs.handoff_read hv ht st

end SSA.RALockTranslation
