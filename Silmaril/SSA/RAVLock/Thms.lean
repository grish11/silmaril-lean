module

public import Silmaril.SSA.RAVLock.Defs
import Silmaril.Proofs.SSA.RAVLock.Owner

/-! Results on Neel Krishnaswami's whole-lock view conjecture (RA-V). -/

public section

namespace SSA.RAV.Lock

open Pool Nom SepAlg
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : ActSig.{0}} {W F X : Type}
  [NomSepAlg A W] [Nominal A F] {s : Cfg A S W F X} {g p r : Part A W F}
  {root t l : A} {v : Views A} {c : Tree (thrSigF A F S).R X} {Q R : F}
  {sem : F → Set (Part A W F)}

/-- A whole cell excludes every other fraction, so this thread must carry
the free lock's published view. -/
theorem Backed.whole (h : Backed root v s) (hf : Fits sem s g)
    (hl : s.lk.val l = some (Q, .free r)) (ht : s.pool.val t = some (c, p))
    (hw : Sub (SSA.cell W l (LCell.full false R)) p) : v.lock l ≤ v.view (untid root t) :=
  Proofs.whole hf.choose_spec.prod (h l Q r hl) ht hw

/-- An acquire by the whole owner adds nothing to its own view. -/
theorem Backed.acquire_view (h : Backed root v s) (hf : Fits sem s g)
    (hl : s.lk.val l = some (Q, .free r)) (ht : s.pool.val t = some (c, p))
    (hw : Sub (SSA.cell W l (LCell.full false R)) p) :
    v.view (untid root t) ⊔ v.lock l = v.view (untid root t) :=
  le_antisymm (RA.View.sup_le le_rfl (h.whole hf hl ht hw)) (RA.View.le_sup_left _ _)

end SSA.RAV.Lock
