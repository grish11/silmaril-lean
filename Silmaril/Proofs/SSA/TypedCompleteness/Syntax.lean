module

public import Silmaril.SSA.TypedCompleteness.Defs

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.TypedCompleteness.Proofs

open Nom Ref SSA.Std HeapTypicality FootprintCompleteness
open Silmaril.SSA.AssertionCompleteness (realize fragment heapStraight)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}

variable {p : sig.CTy} {Δ : Ctx sig}

theorem realize_ren (t : LTm sig Γ l p) (ρ : Ren Γ Δ) :
    (realize (model N) t).ren ρ = realize (model N) (t.ren ρ) := by
  induction t generalizing Δ <;> simp only [realize, LTm.ren, RTm.ren, *]

theorem realize_wk {A : sig.Ty} (t : LTm sig Γ l p) :
    (realize (model N) t).wk (A := A) = realize (model N) t.wk :=
  realize_ren t Ren.wk

theorem realize_subst (t : LTm sig Γ l p) (σ : Subst Γ Δ) :
    (realize (model N) t).subst σ = realize (model N) (t.subst σ) := by
  induction t generalizing Δ <;> simp only [realize, LTm.subst, RTm.subst, *]

theorem realize_single {A : sig.Ty} (t : LTm sig (A :: Γ) l p) (v : Tm sig .pure Γ A) :
    (realize (model N) t).subst₁ v = realize (model N) (t.subst₁ v) :=
  realize_subst t _

theorem realize_ssubst (t : LTm sig Γ l p) (s : Lbl sig Γ k l) :
    (realize (model N) t).ssubst (realize (model N) s) = realize (model N) (t.ssubst s) := by
  induction t <;> simp only [realize, LTm.ssubst, RTm.ssubst, realize_wk, *]

private theorem straight_of_pure {t : LTm sig Γ l p} (h : t.Pure) :
    fragment False (fun f => f ≠ SEOp.ch) t := by
  induction h <;> simp only [fragment, *, and_self]

theorem encode_straight {r : Reg sig Γ l} (h : heapStraight r) : heapStraight (encode r) :=
  ⟨straight_of_pure (LTm.Pure.unpack _ .stoup), h⟩

theorem decode_straight {r : Reg sig Γ (.arr l.erase)} (h : heapStraight r) :
    heapStraight (decode l r) :=
  ⟨straight_of_pure (LTm.Pure.pack _ .stoup), h⟩

theorem den_tab (l : sig.LTy) (r : Reg sig (l.erase :: Γ) k)
    (γ : (model N).env Γ) (a : (model N).lab l) :
    (realize (model N) (LTm.tab l r)).den γ a = (realize (model N) r).den (γ, a) := by
  induction l with
  | arr => rfl
  | top => exact a.elim
  | prod l k ih jh =>
    cases a with
    | inl a =>
      change (realize (model N) (LTm.tab l (r.substTop (.inl (.var .z))))).den γ a = _
      rw [ih, LTm.substTop, ← realize_subst, ← RTm.substTop, RTm.den_substTop]
      simp only [Model.val, Model.var]
    | inr a =>
      change (realize (model N) (LTm.tab k (r.substTop (.inr (.var .z))))).den γ a = _
      rw [jh, LTm.substTop, ← realize_subst, ← RTm.substTop, RTm.den_substTop]
      simp only [Model.val, Model.var]

theorem encode_den (r : Reg sig Γ l) (γ : (model N).env Γ) :
    (realize (model N) (encode r)).den γ = (realize (model N) r).den γ := by
  change Tree.bind _ ((realize (model N) (LTm.unpack l .stoup)).den γ) = _
  have e : (realize (model N) (LTm.unpack l .stoup)).den γ = Tree.ret := by
    funext a
    rw [LTm.unpack, den_tab]
    simp only [LTm.wk, LTm.ren, realize, RTm.den, Model.val, Model.var]
  rw [e, Tree.bind_ret]

theorem encode_valid (L : LTyR (model N) Γ l) (r s : Reg sig Γ l) (P : Assn (model N) Γ) :
    EqReg (tagged L) (realize (model N) (encode r)) (realize (model N) (encode s)) P ↔
      EqReg L (realize (model N) r) (realize (model N) s) P := by
  simp only [EqReg, validReg_none_iff, TypReg, AgreeReg, encode_den]
  rfl

end SSA.TypedCompleteness.Proofs
