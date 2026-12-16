module

public import Silmaril.SSA.RAVLock.Defs
import Silmaril.Proofs.SSA.RAVLock.Counterexample
import Silmaril.Proofs.SSA.RAVLock.Owner
import Silmaril.Proofs.SSA.RAVLock.Forward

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

variable [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {Mem : Type} [NomSepAlg A Mem] {M : Machine A S W} {H : Over M Mem}
  {D B : Finset A} {u u' : St A S X × Views A} {m m' : Mem}

/-- A closed return-safe start has no lock debt. -/
theorem tracked_init {p₀ g₀ : Mem} {V : RA.View A}
    (hs : SafeRetRev M sem D c ((H.erase p₀, emp) : Part A W F))
    (hj : Join p₀ g₀ m) (hc : H.Cur V p₀) (root : A) :
    Tracked H sem root ((H.erase g₀, emp) : Part A W F) (insert root D)
      (St.init (Tree.forget c), Views.init V) m
      (Cfg.closed root c ((H.erase p₀, emp) : Part A W F)) :=
  ⟨safeRet_rinv hs hj hc root, fun _ _ _ h => by cases h⟩

/-- Every scheduler step with names fresh for the annotations keeps a
carrier. The join case accounts for a child's unobservable stop. -/
theorem Tracked.forward (hi : Tracked H sem root g D u m s)
    (hs : RPoolStep H.MR u m B u' m') (hd : Disjoint B D) :
    ∃ D' s', Tracked H sem root g D' u' m' s' :=
  Proofs.forward hi hs hd

/-- Every finite prefix has such an annotation, up to renaming at the
destination. No freshness condition on the given execution is required. -/
theorem Tracked.reaches (hi : Tracked H sem root g D u m s)
    (hr : RPoolReaches H.MR u m u' m') :
    ∃ π : FinPerm A, ∃ D' s', Tracked H sem root g D' (π • u') (π • m') s' :=
  Proofs.reach hr 1 (by rwa [one_smul, one_smul])

/-- RA-V for a tracked configuration. -/
theorem Tracked.whole (hi : Tracked H sem root g D u m s)
    (hl : s.lk.val l = some (Q, .free r)) (ht : s.pool.val t = some (c, p))
    (hw : Sub (SSA.cell W l (LCell.full false R)) p) :
    u.2.lock l ≤ u.2.view (untid root t) :=
  hi.2.whole ⟨_, hi.1.rel.whole.choose_spec⟩ hl ht hw

/-- Goodness and currentness at a single instant do not imply RA-V,
even on the standard history machine with empty memory. -/
theorem rinv_insufficient (t a : A) (hne : a ≠ t) :
    ∃ (D : Finset A) (u : St A (Std.asigD16 A) Unit × Views A)
      (s : Cfg A (Std.asigD16 A) (Heap A) Unit Unit) (p r : Part A (Heap A) Unit)
      (c : Tree (thrSigF A Unit (Std.asigD16 A)).R Unit),
      RInv (over A) (fun _ : Unit => {emp}) t emp D u emp s ∧
      s.lk.val a = some (Unit.unit, .free r) ∧ s.pool.val t = some (c, p) ∧
      Sub (SSA.cell (Heap A) a (LCell.full false Unit.unit)) p ∧
      ¬ u.2.lock a ≤ u.2.view (untid t t) :=
  Proofs.arbitrary t a hne

end SSA.RAV.Lock
