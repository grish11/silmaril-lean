module

public import Silmaril.SSA.RestrictiveExits.Uniform.Thms
public import Silmaril.SSA.RestrictiveExits.Outer.Witnesses

/-!
# Partial lifting of equations on Neel Krishnaswami's threaded heap

See `NOTICES/KrishnaswamiSSA` and *ssa-v2*, `notes/concurrent/theorems.md` §6.1 (S8).
-/

@[expose] public section

namespace Silmaril.SSA.RestrictiveExits.Partial

open _root_.SSA _root_.SSA.Ref _root_.SSA.Std
open scoped ProdAlg

/-- Turn a real region into a label accepting an unused unit argument. -/
def suspend {S : Sig} {Γ : Ctx S} {l : S.LTy} (r : Reg S Γ l) : Lbl S Γ l (.arr .unit) :=
  .lam r.wk

/-- The label version of threaded S8. Both endpoints have exactly the
same partial typing, including the promises at the incoming label. -/
def LabelS8 (N : Type) [DecidableEq N] [Infinite N] (b : Bool) : Prop :=
  ∀ {Γ l k} {r s : Lbl sig Γ l k} {L : LTyR (thr N).parts Γ l} {K : LTyR (thr N).parts Γ k},
    LEqv r s →
    CDer (specs N) (eff N) (ax N) (.lab .part L (r.emb (thr N)) K) →
    CDer (specs N) (eff N) (ax N) (.lab .part L (s.emb (thr N)) K) →
    CDer (specs N) (eff N) (ax N) (.eqLab b L (r.emb (thr N)) (s.emb (thr N)) K)

/-- Keep all inner judgments, exchanges and lock cancellations. -/
def withoutForkCancellation (c : Outer.Law) : Prop :=
  c ≠ .forkJoin ∧ c ≠ .forkFirst

/-- Keep every schema except exchange of two forks and fork past a local region. -/
def withoutForkMotion (c : Outer.Law) : Prop :=
  c ≠ .forkFork ∧ c ≠ .forkPast

/-- Spawn two non-returning regions as unit children. They transfer
nothing. The parent ignores both handles and jumps to its exit. -/
noncomputable def spawnTwo (N : Type) [DecidableEq N] [Infinite N]
    (r s : Reg sig [] .top) : CTm (thr N) [] (.arr .unit) .reg :=
  let E : FmlIn (thr N) [] := Outer.Witness.empty
  .fork E E (.slet .top (r.emb (thr N)))
    (.fork E.wk E.wk (CTm.slet .top (s.emb (thr N))).wk Outer.Witness.jump)

end Silmaril.SSA.RestrictiveExits.Partial
