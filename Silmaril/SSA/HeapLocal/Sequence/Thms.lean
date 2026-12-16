module

public import Silmaril.SSA.HeapLocal.Sequence.Defs

import Silmaril.Proofs.SSA.HeapLocal.Sequence

public section

namespace Silmaril.SSA.HeapLocal

open _root_.SSA _root_.SSA.Nom HeapSlice
variable {A H U V W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A H] [Nominal A U] [Nominal A V] [Nominal A W]

theorem seq_ok {t : U → V → W} (ht : ∀ (π : FinPerm A) x y, π • t x y = t (π • x) (π • y))
    {c : Global A U H} {d : Global A V H} {B D s : Finset A} {u v w : H} {x : U} {y : V}
    (hs : FunSupports (↑s : Set A) d.val) (hb : Disjoint B s) (hd : Disjoint D (supp x))
    (ex : c.val u = Out.ok B (v, x)) (ey : d.val v = Out.ok D (w, y)) :
    (seq c d t ht).val u = Out.ok (B ∪ D) (w, t x y) :=
  Proofs.seq_ok ht hs hb hd ex ey

variable [Store A H] {X Y : Family A H} {b : Bool}

/-- Both global orders produce exactly the framed parallel outcome on every extension. -/
theorem separate (p : tensor (T b X) (T b Y)) {c : Global A X H} {d : Global A Y H}
    (hc : Realises c p.fst) (hd : Realises d p.snd) (g : H) (hg : Disjoint (domain A p.fp) (domain A g)) :
    (leftFirst c d).val (Store.union A p.fp g) = framePair (parallel b X Y p).run g ∧
    (rightFirst c d).val (Store.union A p.fp g) = framePair (parallel b X Y p).run g :=
  Proofs.separate p hc hd g hg

theorem separate_total (p : tensor (T false X) (T false Y)) {c : Global A X H} {d : Global A Y H}
    (hc : Realises c p.fst) (hd : Realises d p.snd) (g : H) (hg : Disjoint (domain A p.fp) (domain A g)) :
    (leftFirst c d).val (Store.union A p.fp g) = (rightFirst c d).val (Store.union A p.fp g) ∧
    (leftFirst c d).val (Store.union A p.fp g) ≠ Out.fail :=
  Proofs.separate_total p hc hd g hg

end Silmaril.SSA.HeapLocal
