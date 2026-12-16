module

public import Silmaril.SSA.HavocDerivations.Response.Thms
import Silmaril.Proofs.SSA.HavocDerivations.Free

/-! # Exchange allocation with inhale, then with a single-cell reset -/

public section

namespace SSA.HavocDerivations.Proofs

open ContextsComparison
open Ref SSA.Std
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

local notation "T" => thr 𝔸
local notation "spec" => Specs.sp (specs 𝔸)
local notation "D" => CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)

variable {Γ : Ctx sig} {k : sig.LTy} {L : LTyR (thr 𝔸).parts Γ k} {b : Bool}
  {Q : Assn (model 𝔸) Γ} {F : CAssn (thr 𝔸) Γ} {l : Tm sig .pure Γ (.base .loc)}
  {w : Tm sig .pure Γ (.base .val)} {r : CTm (thr 𝔸) (.base .loc :: Γ) k .reg} {ε : Fx}

local notation "Loc" => Ty.base SBase.loc

private theorem closed : CLaw.SubstClosed (eff 𝔸) (ax 𝔸) :=
  CLaw.substClosed ax_substClosed

private theorem post :
    (spec SEOp.alloc).postAt w .unit = pt (.var .z) w.wk :=
  Assn.ext fun γ => Set.ext fun h => by
    show h = Heap.single γ.2 ((model 𝔸).val w γ.1) ↔ _
    rw [mem_pt, Std.val_var_z, Model.val_wk']

private noncomputable def put (P : Assn (model 𝔸) Γ) (s : CTm T Γ k .reg) : CTm T Γ k .reg :=
  .inhale .unit P.wk s.wk

private theorem wk_put {A : sig.Ty} (s : CTm T Γ k .reg) :
    (put Q s).wk (A := A) = put Q.wk s.wk := by
  change CTm.inhale .unit (Q.wk.ren Ren.wk.lift) (s.wk.ren Ren.wk.lift) = _
  rw [lift_pred, lift_wk]
  rfl

private theorem put_type {s : CTm T Γ k .reg} (h : D (.reg .part L s ((liftA T Q).star F) ε)) :
    D (.reg .part L (put Q s) F Fx.none) := by
  have t := CDer.inhale (𝓔 := eff 𝔸) (L := L) (P := Q.wk) (F := F) (A := .unit) (ε := ε)
    (h.wk_reg closed .unit)
  exact .subEffectReg .part t (Fx.le_none _)

private theorem put_congr {s t : CTm T Γ k .reg} (h : D (.eqReg b L s t ((liftA T Q).star F))) :
    D (.eqReg b L (put Q s) (put Q t) F) :=
  .congInhale (h.wk_eqReg closed .unit)

private theorem new_type (h : D (.reg .part L.wk r F.wk ε)) :
    D (.reg .part L (.new r) F Fx.none) := by
  have t := CDer.new (𝓔 := eff 𝔸) (L := L) (P := F) (ε := ε) .part
    (.conseq .part h fun _ _ hx => hx.1)
  exact .subEffectReg .part t (Fx.le_none _)

private theorem alloc_type
    (h : D (.reg .part L.wk r ((liftA T (pt (.var .z) w.wk)).star F.wk) ε)) :
    D (.reg .part L (.op SEOp.alloc w r) F Fx.none) := by
  rw [← post] at h
  have o := CDer.op (𝓔 := eff 𝔸) (Sg := specs 𝔸) (L := L) (F := F)
    (ε := ε) .part (f := SEOp.alloc) w .unit h
  rw [alloc_preAt, liftA_emp, emp_star] at o
  exact .subEffectReg .part o (Fx.le_none _)

private theorem expand_alloc
    (h : D (.reg .part L.wk r ((liftA T (pt (.var .z) w.wk)).star F.wk) ε)) :
    D (.eqReg b L (.op SEOp.alloc w r) (.new (put (pt (.var .z) w.wk) r)) F) :=
  .law' (.ax (.allocNew w r)) (alloc_type h) (new_type (put_type h))

private theorem exchange_new
    (h : D (.reg .part L.wk r ((liftA T Q.wk).star F.wk) ε)) :
    D (.eqReg b L (.new (put Q.wk r)) (put Q (.new r)) F) := by
  have a := new_type (L := L) (F := F) (put_type h)
  have c := put_type (new_type (L := L) (F := (liftA T Q).star F) h)
  have law := CLaw.newCommInhale (𝓔 := eff 𝔸) (Ax := ax 𝔸) (Ty := D) (b := b) (L := L)
    (R := F) (P := Q.wk) (r.wk (A := .unit))
  rw [lift_pred, shift_wk] at law
  exact .law' law a c

private theorem exchange_put {P : Assn (model 𝔸) Γ} {s : CTm T Γ k .reg}
    (h : D (.reg .part L s (input Q P F) ε)) :
    D (.eqReg b L (put Q (put P s)) (put P (put Q s)) F) := by
  have c := put_type (put_type h)
  rw [input_swap] at h
  have a := put_type (put_type h)
  have law := CLaw.inhaleInhale (𝓔 := eff 𝔸) (Ax := ax 𝔸) (Ty := D) (b := b) (L := L)
    (R := F) (P := Q.wk) (Q := P.wk) ((s.wk (A := .unit)).wk (A := .unit))
  rw [lift_pred, lift_pred, shift_wk, lift_wk] at law
  have eq : ∀ (X Y : Assn (model 𝔸) Γ),
      put X (put Y s) = .inhale .unit X.wk (.inhale .unit Y.wk.wk s.wk.wk) := by
    intro X Y
    change CTm.inhale .unit X.wk (put Y s).wk = _
    rw [wk_put]
    rfl
  rw [← eq, ← eq] at law
  exact .law' law a c

/-- A unit inhale commutes with allocation. The inhaled assertion
need not be precise or available. The allocated name remains bound. -/
theorem inhale_alloc
    (h : D (.reg .part L.wk r (input Q.wk (pt (.var .z) w.wk) F.wk) ε)) :
    D (.eqReg b L (.inhale .unit Q.wk (CTm.op SEOp.alloc w r).wk)
      (.op SEOp.alloc w (.inhale .unit Q.wk.wk r.wk)) F) := by
  have a := expand_alloc (b := b) (L := L) (w := w) (F := F) (put_type h)
  have e := exchange_put (b := b) h
  have n := CDer.congNew (L := L) (P := F) (e.eqConseq fun _ _ hx => hx.1)
  rw [input_swap] at h
  have c := put_congr (expand_alloc (b := b) (L := L) (w := w) (F := (liftA T Q).star F) h)
  have f := exchange_new (b := b) (L := L) (F := F) (Q := Q) (put_type h)
  exact c.transReg (f.symmReg.transReg (n.transReg a.symmReg))

private theorem alloc_congr {s : CTm T (Loc :: Γ) k .reg}
    (h : D (.eqReg b L.wk r s ((liftA T (pt (.var .z) w.wk)).star F.wk))) :
    D (.eqReg b L (.op SEOp.alloc w r) (.op SEOp.alloc w s) F) := by
  rw [← post] at h
  have e := CDer.congOp (Sg := specs 𝔸) (L := L) (F := F) (f := SEOp.alloc) w .unit h
  rwa [alloc_preAt, liftA_emp, emp_star] at e

private theorem cell_wk (l : Tm sig .pure Γ Loc) :
    (ptAny (𝔸 := 𝔸) l).wk (A := Loc) = ptAny l.wk := by
  rw [Assn.wk_eq_ren, ← Assn.substS_ofRen, ptAny_substS, Tm.subst_ofRen]

private theorem free_alloc
    (h : D (.reg .part L.wk r ((liftA T (pt (.var .z) w.wk)).star F.wk) ε)) :
    D (.eqReg b L (.op SEOp.free l (CTm.op SEOp.alloc w r).wk)
      (.op SEOp.alloc w (.op SEOp.free l.wk r.wk)) ((liftA T (ptAny l)).star F)) := by
  have first := free_type (l := l) ((alloc_type h).wk_reg closed .unit)
  have t := free_type (l := (l.wk : Tm sig .pure (Loc :: Γ) Loc)) (h.wk_reg closed .unit)
  rw [← cell_wk, star_left_comm] at t
  have second := alloc_type (L := L) (w := w) (F := (liftA T (ptAny l)).star F) t
  have a := Std.ax.commute (𝔸 := 𝔸) (L := L) (P := (liftA T (ptAny l)).star F)
    SEOp.alloc SEOp.free w l .unit .unit r.wk (by
      rw [alloc_preAt, free_preAt, emp_star]
      exact fun _ _ ⟨p, u, hp, _, j⟩ => ⟨p, u, hp, trivial, j⟩)
  rw [shift_wk] at a
  exact (CDer.law' (.ax a) second first).symmReg

/-- Removing a named cell commutes with allocating a fresh location.
The assertion may restrict the old contents. -/
theorem exhale_alloc (cell : Q.Entails (ptAny l))
    (h : D (.reg .part L.wk r ((liftA T (pt (.var .z) w.wk)).star F.wk) ε)) :
    D (.eqReg b L (.exhale .unit Q.wk (CTm.op SEOp.alloc w r).wk)
      (.op SEOp.alloc w (.exhale .unit Q.wk.wk r.wk)) ((liftA T Q).star F)) := by
  have hw : (Q.wk (A := Loc)).Entails (ptAny l.wk) := by
    rw [← cell_wk]
    exact fun γ => cell γ.1
  have sub : ((liftA T Q).star F).Entails ((liftA T (ptAny l)).star F) := by
    rintro γ _ ⟨p, u, ⟨hp, ht, ho⟩, hu, j⟩
    exact ⟨p, u, ⟨cell γ hp, ht, ho⟩, hu, j⟩
  have first := cell_eq (b := b) cell ((alloc_type h).wk_reg closed .unit)
  have second := cell_eq (b := b) hw (h.wk_reg closed .unit)
  rw [star_left_comm] at second
  have e := alloc_congr (L := L) (w := w) (F := (liftA T Q).star F) second
  exact first.symmReg.transReg (((free_alloc h).eqConseq sub).transReg e)

/-- Commute-havoc for allocation when Q restricts a named cell.
The suffix can use the fresh address, its contents and the restored
cell. The concurrent frame may contain tokens or obligations. -/
theorem alloc_commute (cell : Q.Entails (ptAny l))
    (h : D (.reg .part L.wk r (input Q.wk ((spec SEOp.alloc).postAt w .unit) F.wk) ε)) :
    D (.eqReg b L (CTm.havoc Q (.op SEOp.alloc w r))
      (.op SEOp.alloc w (CTm.havoc Q.wk r)) ((liftA T Q).star F)) := by
  rw [post] at h
  have m := (inhale_alloc (b := b) h).wk_eqReg closed .unit
  have e := CDer.congExhale (L := L) (F := F) (P := Q.wk) .unit (restrict_cell cell)
    (m.eqConseq fun _ _ hx => hx.1)
  have t := exhale_alloc (b := b) (L := L) (w := w) (F := F) cell (put_type h)
  rw [reset, reset]
  exact e.transReg t

/-- Havoc-past for allocation, with the same hypotheses as exchange. -/
theorem alloc_past (cell : Q.Entails (ptAny l))
    (h : D (.reg .part L.wk r (input Q.wk ((spec SEOp.alloc).postAt w .unit) F.wk) ε)) :
    D (.eqReg b L (CTm.havoc Q (.op SEOp.alloc w (CTm.havoc Q.wk r)))
      (.op SEOp.alloc w (CTm.havoc Q.wk r)) ((liftA T Q).star F)) := by
  have e := alloc_commute (b := b) cell h
  rw [post, input_swap] at h
  have o := alloc_type (L := L) (F := (liftA T Q).star F) (w := w) h
  exact past_of_exchange (restrict_cell cell) o e

end SSA.HavocDerivations.Proofs
