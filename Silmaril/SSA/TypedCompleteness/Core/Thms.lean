module

public import Silmaril.SSA.TypedCompleteness.Core.Defs
import Silmaril.Proofs.SSA.TypedCompleteness.Core.Reduction

/-!
# Bounded comparison heaps in Neel Krishnaswami's typed C2

New results for *ssa-v2*, `notes/lab-assertions.md` §6.4.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.TypedCompleteness.Core

open Nom SepAlg Ref SSA.Std HeapTypicality

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A : sig.Ty}
  {r s : RTm (model N) Γ (.arr A) .reg} {d n e m : ℕ} {P : Assn (model N) Γ}
  {γ : (model N).env Γ} {w q : Heap N} {B : Finset N} {a : (model N).ty A}

/-- Choose binders away from any finite set. Reuse the same run
after removing any frame that avoids the visited addresses. -/
theorem replay (hr : Block A d n r) (γ : (model N).env Γ) (w : Heap N) (E : Finset N)
    (hs : ¬ (model N).M.Faults (r.den γ) w) :
    ∃ D B a u, D.card ≤ d ∧ B.card ≤ n ∧ Disjoint B E ∧ Replays r γ w D B a u :=
  Proofs.replay hr γ w E hs

/-- Every successful representative on a safe input describes the entire outcome. -/
theorem single (hr : Block A d n r) (hs : ¬ (model N).M.Faults (r.den γ) w)
    (hx : (model N).M.Exits (r.den γ) w B a q) :
    (model N).M.OutIs (r.den γ) w {Res.mk B (a, q)} :=
  Proofs.single hr hs hx

/-- Cancel a common frame under nominal restriction. The private
names must avoid all names of the frame, including stored ones. -/
theorem cancel {X : Type} [Nominal N X] {a b : X} {q' u u' g : Heap N} {C : Finset N}
    (hj : Join q g u) (hj' : Join q' g u')
    (hb : Disjoint B (supp g)) (hc : Disjoint C (supp g))
    (eq : Res.mk B (a, u) = Res.mk C (b, u')) : Res.mk B (a, q) = Res.mk C (b, q') :=
  Proofs.cancel hj hj' hb hc eq

/-- Find a subheap on which both programs remain safe and agree. -/
theorem shared (hr : Block A d n r) (hs : Block A e m s) (nf : ¬ (model N).M.Faults (r.den γ) w)
    (eq : (model N).M.out (r.den γ) w = (model N).M.out (s.den γ) w) :
    ∃ h g, Join h g w ∧ h.dom.card ≤ d + e ∧ ¬ (model N).M.Faults (r.den γ) h ∧
      (model N).M.out (r.den γ) h = (model N).M.out (s.den γ) h :=
  Proofs.shared hr hs nf eq

/-- Bare safety alone gives a total deterministic nonblocking typing
at a universal exit on unbounded heaps. -/
theorem total (hr : Block A d n r) (ok : ∀ γ w, w ∈ P.sat γ → ¬ (model N).M.Faults (r.den γ) w) :
    Der (specs N) (effects N) (.reg .tot (.arr A .top .one) r P Fx.detNb) :=
  Proofs.total hr ok

/-- No supplied typings. At most one allocation per path in the
left term. The right term can use arbitrarily many. -/
theorem one (hr : Block A d n r) (hs : Block A e m s) (hn : n ≤ 1)
    (h : ∀ γ w, w ∈ P.sat γ → ¬ (model N).M.Faults (r.den γ) w ∧
      (model N).M.out (r.den γ) w = (model N).M.out (s.den γ) w) :
    Der (specs N) (effects N) (.eqReg (.arr A .top .one) r s P) :=
  Proofs.one hr hs hn h

/-- At any contract with both typings, the same syntactic bound suffices. -/
theorem one_iff (hr : Block A d n r) (hs : Block A e m s) (hn : n ≤ 1)
    {L : LTyR (model N) Γ (.arr A)} {ε δ : Fx}
    (tr : Der (specs N) (effects N) (.reg .part L r P ε))
    (ts : Der (specs N) (effects N) (.reg .part L s P δ)) :
    EqReg L r s P ↔ Der (specs N) (effects N) (.eqReg L r s P) :=
  Proofs.one_iff hr hs hn tr ts

/-- Exact reduction to bare comparisons with at most one owned
input per environment, no supplied typings and unrestricted allocation. -/
theorem typedC2_iff_exact : TypedC2 N ↔ ExactC2 N :=
  Proofs.typedC2_iff_exact

end SSA.TypedCompleteness.Core
