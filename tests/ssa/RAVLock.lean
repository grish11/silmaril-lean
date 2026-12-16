module

import Silmaril.SSA.RAVLock.Thms

/-! Neel Krishnaswami's RA-V on the standard history machine. -/

open SSA SSA.Pool SSA.Nom SSA.SepAlg SSA.RAV SSA.RAV.Lock
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {F X : Type} [Nominal A F] [Nominal A X] {D : Finset A}
  {sem : F → Set (Part A (Heap A) F)} {root : A}
  {c : Tree (thrSigF A F (Std.asigD16 A)).R X}
  {u : St A (Std.asigD16 A) X × Views A} {V : RA.View A}
  {p g m m' : RAV.Mem A}

example (hs : SafeRetRev (Std.machD16 A) sem D c ((over A).erase p, emp))
    (hj : Join p g m) (hv : (over A).Cur V p)
    (hr : RPoolReaches (over A).MR (St.init (Tree.forget c), Views.init V) m u m') :
    ∃ π : FinPerm A, ∃ D' s, Tracked (over A) sem root ((over A).erase g, emp)
      D' (π • u) (π • m') s ∧
      ∀ l t R Q r k q, s.lk.val l = some (Q, .free r) → s.pool.val t = some (k, q) →
        Sub (SSA.cell (Heap A) l (LCell.full false R)) q →
        (π • u).2.lock l ≤ (π • u).2.view (untid root t) := by
  obtain ⟨π, D', s, hi⟩ := (tracked_init hs hj hv root).reaches hr
  exact ⟨π, D', s, hi, fun _ _ _ _ _ _ _ hl ht hw => hi.whole hl ht hw⟩

#check rinv_insufficient (0 : ℤ) 1 (by decide)

#print axioms Backed.acquire_view
#print axioms Tracked.reaches
#print axioms rinv_insufficient
