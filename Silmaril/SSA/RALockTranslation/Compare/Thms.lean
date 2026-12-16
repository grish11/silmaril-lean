module

public import Silmaril.SSA.RALockTranslation.Compare.Defs
import Silmaril.Proofs.SSA.RALockTranslation.Compare

/-! Synchronized and unsynchronized reads on the same post-write store
of Neel Krishnaswami's RA machine. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A : Type} [DecidableEq A] [Infinite A]

/-- Refine the unlocked history example with currency at the writer
and the pointwise frame property of that same post-write state. -/
theorem writer_successor {l ρ x : A} (hl : l ≠ ρ) (hx : l ≠ x) (hr : ρ ≠ x) (m n : ℕ)
    {f w : WStore A (Val A)} (frame : Join (SeparationComparison.History.initial l ρ x m) f w) :
    ∃ s U H, (raW A (Val A)).Step (Tree.op ⟨RKind.write, (l, x, .num n)⟩) w ∅ (Tree.ret ()) s ∧
      (∀ b : Val A, b = .num m ∨ b = .num n →
        ∃ t, (raW A (Val A)).Step (Tree.op ⟨RKind.read, (ρ, x)⟩) s ∅ (Tree.ret b) t) ∧
      s.val.val l = some (.view U) ∧ s.val.val ρ = some (.view View.zero) ∧
      Visible s l x H (.num n) ∧ (∀ a, a ≠ l → a ≠ x → s.val.val a = w.val.val a) :=
  Proofs.writer_successor hl hx hr m n frame

/-- Start with the writer holding the lock. From one and the same successor
of its write the unlocked reader can get either payload. Every adjacent
handoff exists as individual steps and forces precisely the new payload. -/
theorem compare_reads {l ρ x : A} (hl : l ≠ ρ) (hx : l ≠ x) (hr : ρ ≠ x) (m n : ℕ)
    {f w : WStore A (Val A)} (frame : Join (SeparationComparison.History.initial l ρ x m) f w) :
    let g := cellRegistry l x
    let M := lockMachine g.locks
    ∃ s, M.Step (memOp One ⟨.write, (l, x, .num n)⟩) (w, Free.some ∅) ∅
        (Tree.ret ()) (s, Free.some ∅) ∧
      (∀ b : Val A, b = .num m ∨ b = .num n →
        ∃ t, M.Step (memOp One ⟨.read, (ρ, x)⟩) (s, Free.some ∅) ∅ (Tree.ret b) t) ∧
      (∃ a z, Handoff g () ρ s ∅ a z) ∧
      (∀ a z, Handoff g () ρ s ∅ a z → ∀ B b,
        (∃ t, M.Step (memOp One ⟨.read, (l, x)⟩) z B (Tree.ret b) t) ↔ B = ∅ ∧ b = .num n) :=
  Proofs.compare_reads hl hx hr m n frame

end SSA.RALockTranslation
