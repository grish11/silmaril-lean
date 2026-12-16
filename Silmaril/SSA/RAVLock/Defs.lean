module

public import Silmaril.SSA.KrishnaswamiB387.RA.Forward.Thms

/-!
# Who carries a free lock's published view?

New definitions for Neel Krishnaswami's whole-lock conjecture (RA-V),
`ssa-v2`, `notes/concurrent/ra/proofs.md` at `b387723`.
-/

@[expose] public section

namespace SSA.RAV.Lock

open Pool Nom SepAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : ActSig.{0}} {W F X : Type}
  [NomSepAlg A W] [Nominal A F]

/-- A nonempty lock cell has strictly positive fractional ownership. -/
def Has (p : Part A W F) (l : A) : Prop := l ∈ p.2.2.1.dom

/-- Some fraction is held at a view at least `U`. A stopped child or
the invariant of another free lock can carry the fraction. -/
inductive Carrier (root : A) (v : Views A) (s : Cfg A S W F X) (l : A)
    (U : RA.View A) : Prop where
  | thread {t c p} : s.pool.val t = some (c, p) → Has p l → U ≤ v.view (untid root t) →
      Carrier root v s l U
  | stopped {a Q p} : s.th.val a = some (Q, .stopped p) → Has p l → U ≤ v.view (untid root a) →
      Carrier root v s l U
  | lock {k Q p} : s.lk.val k = some (Q, .free p) → Has p l → U ≤ v.lock k →
      Carrier root v s l U

/-- For every free lock at least one current holder remembers its publication. -/
def Backed (root : A) (v : Views A) (s : Cfg A S W F X) : Prop :=
  ∀ l Q r, s.lk.val l = some (Q, .free r) → Carrier root v s l (v.lock l)

end SSA.RAV.Lock
