module

public import Silmaril.SSA.RALockTranslation.Dispatch.Defs
import Silmaril.Proofs.SSA.RALockTranslation.Dispatch

/-! Exact memory and ownership-transfer steps in Neel Krishnaswami's
named lock machine, §§8.7, 9.4(d). See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A X Srt L : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {El : Srt → Type} [∀ i, Nominal A (El i)] [DecidableEq L]
  (g : Registry A L El) {w : WStore A (Val A)} {F : Finset L} {B : Finset A}

theorem dispatch (i : L) :
    g.locks.op (g.acq i) = some (.acq i) ∧ g.locks.op (g.rel i) = some (.rel i) :=
  Proofs.dispatch g i

theorem ordinary (a : (raSig A (Val A)).Act) :
    g.locks.op (baseAct A _ El a) = none :=
  Proofs.ordinary g a

/-- Take blocks on a held lock. An actual acquisition leaves all cells in place. -/
theorem take_step (i : L) (b : El (g.sort i)) (z : WStore A (Val A) × Free L) :
    (lockMachine g.locks).Step (takeOp (g.family i)) (w, Free.some F) B (Tree.ret b) z ↔
    i ∈ F ∧ b = g.index i ∧ z = (w, Free.some (F.erase i)) ∧ B = ∅ :=
  Proofs.take_step g i b z

/-- Registered release has no owner test. It only inserts the free bit. -/
theorem give_step (i : L) (b : El (g.sort i)) (z : WStore A (Val A) × Free L) :
    (lockMachine g.locks).Step (exhaleOp (g.family i)) (w, Free.some F) B (Tree.ret b) z ↔
    b = g.index i ∧ z = (w, Free.some (insert i F)) ∧ B = ∅ :=
  Proofs.give_step g i b z

/-- In the global machine the memory step is precisely the original
well-formed RA step, including its binder and exact reply. -/
theorem memory_step (a : (raSig A (Val A)).Act) (b : (raSig A (Val A)).Ret a.kind)
    (z : WStore A (Val A) × Free L) :
    (lockMachine g.locks).Step (memOp El a) (w, Free.some F) B (Tree.ret b) z ↔
    z.2 = Free.some F ∧ (raW A (Val A)).Step (Tree.op a) w B (Tree.ret b) z.1 :=
  Proofs.memory_step g a b z

end SSA.RALockTranslation
