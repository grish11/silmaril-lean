module

public import Silmaril.SSA.RALockTranslation.Visible.Thms

/-! Handoff between successive owners of Neel Krishnaswami's named lock.
The four operations are individual original machine steps. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples

variable {A Srt L : Type} [DecidableEq A] [Infinite A]
  {El : Srt → Type} [∀ i, Nominal A (El i)] [DecidableEq L]
  {g : Registry A L El} {i : L} {ρ n x : A} {U T : View A} {H : Hist A (Val A)}
  {v b : Val A} {F : Finset L} {B : Finset A} {w : WStore A (Val A)}
  {z z' : WStore A (Val A) × Free L}

/-- The end of the first section followed by the start of the second.
The writer keeps n. The reader arrives with ρ and uses the lock key inside.
Intermediate stores and free-lock components are those of the actual machine. -/
def Handoff (g : Registry A L El) (i : L) (ρ : A) (w : WStore A (Val A))
    (F : Finset L) (n : A) (z : WStore A (Val A) × Free L) : Prop :=
  let M := lockMachine g.locks
  ∃ p q r,
    M.Step (memOp El ⟨.fork, g.key i⟩) (w, Free.some F) {n} (Tree.ret n) p ∧
    M.Step (exhaleOp (g.family i)) p ∅ (Tree.ret (g.index i)) q ∧
    M.Step (takeOp (g.family i)) q ∅ (Tree.ret (g.index i)) r ∧
    M.Step (memOp El ⟨.join, (g.key i, ρ)⟩) r ∅ (Tree.ret ()) z

end SSA.RALockTranslation
