module

public import Silmaril.SSA.RALockTranslation.Compare.Defs

/-! Synchronized and unsynchronized reads on the same post-write store
of Neel Krishnaswami's RA machine. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.RALockTranslation.Proofs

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
      Visible s l x H (.num n) ∧ (∀ a, a ≠ l → a ≠ x → s.val.val a = w.val.val a) := by
  let H : Hist A (Val A) := Hist.empty.add 0 (.num m, View.zero)
  have hj : Join (initial {l, ρ} (Heap.single x (.num m))) f.val w.val := frame
  have hu : w.val.val l = some (.view View.zero) := Store.join_val hj (by simp [initial])
  have ht : w.val.val ρ = some (.view View.zero) := Store.join_val hj (by simp [initial])
  have hh : w.val.val x = some (.hist H) := Store.join_val hj (by
    simp [initial, H, Heap.single_val, hx.symm, hr.symm])
  have hv : Visible w l x H (.num m) := by
    refine ⟨View.zero, View.zero, hu, hh, ⟨?_, ?_⟩, Hist.add_msg_self _ _ _⟩
    · change H.msg 0 ≠ none
      rw [show H.msg 0 = some _ from Hist.add_msg_self _ _ _]
      exact Option.some_ne_none _
    intro j hj'
    by_cases he : j = 0
    · exact le_of_eq he
    exact (hj' (Hist.add_msg_ne _ _ he)).elim
  obtain ⟨s, hw, hs⟩ := SeparationComparison.History.after_write hl hx hr m n frame
  obtain ⟨_, t, _, _, he, hv'⟩ := publish hv hu hw
  have ht' : s.val.val ρ = some (.view View.zero) := by
    rw [he, Store.put_val_ne _ _ hl.symm, Store.put_val_ne _ _ hr, ht]
  have hu' : s.val.val l = some (.view (View.zero.set x t)) := by rw [he, Store.put_val_self]
  refine ⟨s, _, _, hw, hs, hu', ht', hv', fun a h₁ h₂ => ?_⟩
  rw [he, Store.put_val_ne _ _ h₁, Store.put_val_ne _ _ h₂]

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
        (∃ t, M.Step (memOp One ⟨.read, (l, x)⟩) z B (Tree.ret b) t) ↔ B = ∅ ∧ b = .num n) := by
  let g := cellRegistry l x
  obtain ⟨s, _, _, hw, hs, hu', ht', hv', _⟩ := writer_successor hl hx hr m n frame
  refine ⟨s, (memory_step g _ _ _).mpr ⟨rfl, hw⟩, ?_,
    handoff_exists (g := g) (i := ()) hl hu' ht', fun _ _ st _ _ => handoff_read hv' ht' st⟩
  intro b hb
  obtain ⟨t, hr'⟩ := hs b hb
  exact ⟨(t, Free.some ∅), (memory_step g _ _ _).mpr ⟨rfl, hr'⟩⟩

end SSA.RALockTranslation.Proofs
