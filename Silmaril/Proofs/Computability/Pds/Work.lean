module

public import Silmaril.Computability.Pds.Work.Defs
public import Silmaril.Proofs.Computability.Pds.Grammar

@[expose] public section

namespace Silmaril.Proofs.Computability.Pds.Work

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Stage
open Silmaril.Computability.Pds.Grammar
open Silmaril.Computability.Pds.Work
open Silmaril.Proofs.Computability.Pds.Grammar
open Turing

/-! ## The work-stack transitions

Each builder's transitions, proved once against a hypothesis of the form
`M L = copyStmt src dst L cont`, for an arbitrary machine over the grammar's stacks. -/

section Steps

variable {Λ : Type} {M : Λ → TM2.Stmt alph Λ St}

theorem step_copy_cons (L : Λ) (src dst : Ctr) (again cont : Λ)
    (hL : M L = copyStmt src dst again cont) (hne : dst ≠ src) (s : St) (bs o : List Bool)
    (cs : Ctr → List Unit) (t : List Unit) (h : cs src = () :: t) :
    TM2.step M (cfg s L bs o cs)
      = some (cfg .start again bs o
          (Function.update (Function.update cs src t) dst (() :: cs dst))) := by
  have hcs : stks bs o cs (Stk.ctr src) = () :: t := h
  show some (TM2.stepAux (M L) s (stks bs o cs)) = _
  rw [hL, copyStmt]
  have hdst : stks bs o (Function.update cs src t) (Stk.ctr dst) = cs dst :=
    Function.update_of_ne hne _ _
  simp only [TM2.stepAux, hcs, List.head?_cons, List.tail_cons]
  rw [upd_ctr, hdst, upd_ctr]
  rfl

theorem step_copy_nil (L : Λ) (src dst : Ctr) (again cont : Λ)
    (hL : M L = copyStmt src dst again cont) (s : St) (bs o : List Bool)
    (cs : Ctr → List Unit) (h : cs src = []) :
    TM2.step M (cfg s L bs o cs) = some (cfg .start cont bs o cs) := by
  have hcs : stks bs o cs (Stk.ctr src) = [] := h
  show some (TM2.stepAux (M L) s (stks bs o cs)) = _
  rw [hL, copyStmt]
  simp only [TM2.stepAux, hcs, List.head?_nil, List.tail_nil, beq_self_eq_true]
  rw [upd_ctr, ctr_eq_self cs src h]
  rfl

theorem step_dup_cons (L : Λ) (src d₁ d₂ : Ctr) (again cont : Λ)
    (hL : M L = dupStmt src d₁ d₂ again cont) (h1 : d₁ ≠ src) (h2 : d₂ ≠ src)
    (h12 : d₂ ≠ d₁) (s : St) (bs o : List Bool) (cs : Ctr → List Unit) (t : List Unit)
    (h : cs src = () :: t) :
    TM2.step M (cfg s L bs o cs)
      = some (cfg .start again bs o
          (Function.update (Function.update (Function.update cs src t) d₁ (() :: cs d₁)) d₂
            (() :: cs d₂))) := by
  have hcs : stks bs o cs (Stk.ctr src) = () :: t := h
  show some (TM2.stepAux (M L) s (stks bs o cs)) = _
  rw [hL, dupStmt]
  have h1' : stks bs o (Function.update cs src t) (Stk.ctr d₁) = cs d₁ :=
    Function.update_of_ne h1 _ _
  have h2' : stks bs o (Function.update (Function.update cs src t) d₁ (() :: cs d₁))
      (Stk.ctr d₂) = cs d₂ := by
    show Function.update (Function.update cs src t) d₁ (() :: cs d₁) d₂ = cs d₂
    rw [Function.update_of_ne h12, Function.update_of_ne h2]
  simp only [TM2.stepAux, hcs, List.head?_cons, List.tail_cons]
  rw [upd_ctr, h1', upd_ctr, h2', upd_ctr]
  rfl

theorem step_dup_nil (L : Λ) (src d₁ d₂ : Ctr) (again cont : Λ)
    (hL : M L = dupStmt src d₁ d₂ again cont) (s : St) (bs o : List Bool)
    (cs : Ctr → List Unit) (h : cs src = []) :
    TM2.step M (cfg s L bs o cs) = some (cfg .start cont bs o cs) := by
  have hcs : stks bs o cs (Stk.ctr src) = [] := h
  show some (TM2.stepAux (M L) s (stks bs o cs)) = _
  rw [hL, dupStmt]
  simp only [TM2.stepAux, hcs, List.head?_nil, List.tail_nil, beq_self_eq_true]
  rw [upd_ctr, ctr_eq_self cs src h]
  rfl

theorem step_clear_cons (L : Λ) (d : Ctr) (again cont : Λ)
    (hL : M L = clearStmt d again cont) (s : St) (bs o : List Bool)
    (cs : Ctr → List Unit) (t : List Unit) (h : cs d = () :: t) :
    TM2.step M (cfg s L bs o cs)
      = some (cfg .start again bs o (Function.update cs d t)) := by
  have hcs : stks bs o cs (Stk.ctr d) = () :: t := h
  show some (TM2.stepAux (M L) s (stks bs o cs)) = _
  rw [hL, clearStmt]
  simp only [TM2.stepAux, hcs, List.head?_cons, List.tail_cons]
  rw [upd_ctr]
  rfl

theorem step_clear_nil (L : Λ) (d : Ctr) (again cont : Λ)
    (hL : M L = clearStmt d again cont) (s : St) (bs o : List Bool)
    (cs : Ctr → List Unit) (h : cs d = []) :
    TM2.step M (cfg s L bs o cs) = some (cfg .start cont bs o cs) := by
  have hcs : stks bs o cs (Stk.ctr d) = [] := h
  show some (TM2.stepAux (M L) s (stks bs o cs)) = _
  rw [hL, clearStmt]
  simp only [TM2.stepAux, hcs, List.head?_nil, List.tail_nil, beq_self_eq_true]
  rw [upd_ctr, ctr_eq_self cs d h]
  rfl

/-! ### The comparison's four transitions -/

theorem step_eq_both (L : Λ) (a b : Ctr) (again eqL neqL : Λ)
    (hL : M L = eqStmt a b again eqL neqL) (s : St) (bs o : List Bool)
    (cs : Ctr → List Unit) (ta tb : List Unit) (ha : cs a = () :: ta)
    (hb : Function.update cs a ta b = () :: tb) :
    TM2.step M (cfg s L bs o cs)
      = some (cfg .start again bs o (Function.update (Function.update cs a ta) b tb)) := by
  have hca : stks bs o cs (Stk.ctr a) = () :: ta := ha
  have hcb : stks bs o (Function.update cs a ta) (Stk.ctr b) = () :: tb := hb
  show some (TM2.stepAux (M L) s (stks bs o cs)) = _
  rw [hL, eqStmt]
  simp only [TM2.stepAux, hca, List.head?_cons, List.tail_cons]
  rw [upd_ctr]
  simp only [hcb, List.head?_cons, List.tail_cons]
  rw [upd_ctr]
  rfl

theorem step_eq_aEmpty_bEmpty (L : Λ) (a b : Ctr) (again eqL neqL : Λ)
    (hL : M L = eqStmt a b again eqL neqL) (s : St) (bs o : List Bool)
    (cs : Ctr → List Unit) (ha : cs a = []) (hb : cs b = []) :
    TM2.step M (cfg s L bs o cs) = some (cfg .start eqL bs o cs) := by
  have hca : stks bs o cs (Stk.ctr a) = [] := ha
  have hcb : stks bs o cs (Stk.ctr b) = [] := hb
  show some (TM2.stepAux (M L) s (stks bs o cs)) = _
  rw [hL, eqStmt]
  simp only [TM2.stepAux, hca, List.head?_nil, List.tail_nil, beq_self_eq_true]
  rw [upd_ctr, ctr_eq_self cs a ha]
  simp only [hcb, List.head?_nil, List.tail_nil, beq_self_eq_true]
  rw [upd_ctr, ctr_eq_self cs b hb]
  rfl

theorem step_eq_aEmpty_bCons (L : Λ) (a b : Ctr) (again eqL neqL : Λ)
    (hL : M L = eqStmt a b again eqL neqL) (s : St) (bs o : List Bool)
    (cs : Ctr → List Unit) (tb : List Unit) (ha : cs a = []) (hb : cs b = () :: tb) :
    TM2.step M (cfg s L bs o cs)
      = some (cfg .start neqL bs o (Function.update cs b tb)) := by
  have hca : stks bs o cs (Stk.ctr a) = [] := ha
  have hcb : stks bs o cs (Stk.ctr b) = () :: tb := hb
  show some (TM2.stepAux (M L) s (stks bs o cs)) = _
  rw [hL, eqStmt]
  simp only [TM2.stepAux, hca, List.head?_nil, List.tail_nil, beq_self_eq_true]
  rw [upd_ctr, ctr_eq_self cs a ha]
  simp only [hcb, List.head?_cons, List.tail_cons]
  rw [upd_ctr]
  rfl

theorem step_eq_aCons_bEmpty (L : Λ) (a b : Ctr) (again eqL neqL : Λ)
    (hL : M L = eqStmt a b again eqL neqL) (s : St) (bs o : List Bool)
    (cs : Ctr → List Unit) (ta : List Unit) (ha : cs a = () :: ta)
    (hb : Function.update cs a ta b = []) :
    TM2.step M (cfg s L bs o cs)
      = some (cfg .start neqL bs o (Function.update cs a ta)) := by
  have hca : stks bs o cs (Stk.ctr a) = () :: ta := ha
  have hcb : stks bs o (Function.update cs a ta) (Stk.ctr b) = [] := hb
  show some (TM2.stepAux (M L) s (stks bs o cs)) = _
  rw [hL, eqStmt]
  simp only [TM2.stepAux, hca, List.head?_cons, List.tail_cons]
  rw [upd_ctr]
  simp only [hcb, List.head?_nil, List.tail_nil, beq_self_eq_true]
  rw [upd_ctr, ctr_eq_self _ b hb]
  rfl

/-! ### Restoring the input, the tallying tag, the flag and the verdict -/

theorem step_restore_cons (L : Λ) (again cont : Λ) (hL : M L = restoreStmt again cont)
    (s : St) (bs : List Bool) (b : Bool) (o : List Bool) (cs : Ctr → List Unit) :
    TM2.step M (cfg s L bs (b :: o) cs) = some (cfg (.got b) again (b :: bs) o cs) := by
  show some (TM2.stepAux (M L) s (stks bs (b :: o) cs)) = _
  rw [hL, restoreStmt]
  show some (TM2.Cfg.mk (some again) (St.got b)
      (Function.update (Function.update (stks bs (b :: o) cs) Stk.out o) Stk.inp
        (b :: bs))) = _
  rw [upd_out, upd_inp]
  rfl

theorem step_restore_nil (L : Λ) (again cont : Λ) (hL : M L = restoreStmt again cont)
    (s : St) (bs : List Bool) (cs : Ctr → List Unit) :
    TM2.step M (cfg s L bs [] cs) = some (cfg .start cont bs [] cs) := by
  show some (TM2.stepAux (M L) s (stks bs [] cs)) = _
  rw [hL, restoreStmt]
  show some (TM2.Cfg.mk (some cont) St.start
      (Function.update (stks bs ([] : List Bool) cs) Stk.out [])) = _
  rw [upd_out]
  rfl

theorem step_tagTally_left (L : Λ) (d : Ctr) (left right : Λ)
    (hL : M L = tagSecondTally d left right) (bs o : List Bool) (cs : Ctr → List Unit) :
    TM2.step M (cfg (.got true) L (false :: bs) o cs)
      = some (cfg .start left bs (false :: o) cs) := by
  show some (TM2.stepAux (M L) (St.got true) (stks (false :: bs) o cs)) = _
  rw [hL, tagSecondTally]
  show some (TM2.Cfg.mk (some left) St.start
      (Function.update (Function.update (stks (false :: bs) o cs) Stk.inp bs) Stk.out
        (false :: o))) = _
  rw [upd_inp, upd_out]
  rfl

theorem step_tagTally_right (L : Λ) (d : Ctr) (left right : Λ)
    (hL : M L = tagSecondTally d left right) (bs o : List Bool) (cs : Ctr → List Unit) :
    TM2.step M (cfg (.got true) L (true :: bs) o cs)
      = some (cfg .start right bs (true :: o) (Function.update cs d (() :: cs d))) := by
  show some (TM2.stepAux (M L) (St.got true) (stks (true :: bs) o cs)) = _
  rw [hL, tagSecondTally]
  show some (TM2.Cfg.mk (some right) St.start
      (Function.update (Function.update (Function.update (stks (true :: bs) o cs) Stk.inp bs)
        Stk.out (true :: o)) (Stk.ctr d) (() :: cs d))) = _
  rw [upd_inp, upd_out, upd_ctr]
  rfl

theorem step_tagTally_nil (L : Λ) (d : Ctr) (left right : Λ)
    (hL : M L = tagSecondTally d left right) (b : Bool) (o : List Bool)
    (cs : Ctr → List Unit) :
    TM2.step M (cfg (.got b) L [] o cs) = some (hlt .reject [] o cs) := by
  show some (TM2.stepAux (M L) (St.got b) (stks [] o cs)) = _
  rw [hL, tagSecondTally]
  cases b with
  | false =>
    show some (TM2.Cfg.mk none St.reject
        (Function.update (stks ([] : List Bool) o cs) Stk.inp [])) = _
    rw [upd_inp]
    rfl
  | true =>
    show some (TM2.Cfg.mk none St.reject
        (Function.update (stks ([] : List Bool) o cs) Stk.inp [])) = _
    rw [upd_inp]
    rfl

theorem step_tagTally_bad (L : Λ) (d : Ctr) (left right : Λ)
    (hL : M L = tagSecondTally d left right) (b : Bool) (bs o : List Bool)
    (cs : Ctr → List Unit) :
    TM2.step M (cfg (.got false) L (b :: bs) o cs) = some (hlt .reject bs o cs) := by
  show some (TM2.stepAux (M L) (St.got false) (stks (b :: bs) o cs)) = _
  rw [hL, tagSecondTally]
  show some (TM2.Cfg.mk none St.reject
      (Function.update (stks (b :: bs) o cs) Stk.inp bs)) = _
  rw [upd_inp]
  rfl

theorem step_setFlag (L : Λ) (cont : Λ) (hL : M L = setFlagStmt cont) (s : St)
    (bs o : List Bool) (cs : Ctr → List Unit) :
    TM2.step M (cfg s L bs o cs)
      = some (cfg s cont bs o (Function.update cs .flag (() :: cs .flag))) := by
  show some (TM2.stepAux (M L) s (stks bs o cs)) = _
  rw [hL, setFlagStmt]
  show some (TM2.Cfg.mk (some cont) s
      (Function.update (stks bs o cs) (Stk.ctr Ctr.flag) (() :: cs .flag))) = _
  rw [upd_ctr]
  rfl

theorem step_inputDone_nil (L : Λ) (cont : Λ) (hL : M L = inputDoneStmt cont) (s : St)
    (o : List Bool) (cs : Ctr → List Unit) :
    TM2.step M (cfg s L [] o cs) = some (cfg .start cont [] o cs) := by
  show some (TM2.stepAux (M L) s (stks [] o cs)) = _
  rw [hL, inputDoneStmt]
  show some (TM2.Cfg.mk (some cont) St.start
      (Function.update (stks ([] : List Bool) o cs) Stk.inp [])) = _
  rw [upd_inp]
  rfl

theorem step_inputDone_cons (L : Λ) (cont : Λ) (hL : M L = inputDoneStmt cont) (s : St)
    (b : Bool) (bs o : List Bool) (cs : Ctr → List Unit) :
    TM2.step M (cfg s L (b :: bs) o cs) = some (hlt .reject bs o cs) := by
  show some (TM2.stepAux (M L) s (stks (b :: bs) o cs)) = _
  rw [hL, inputDoneStmt]
  show some (TM2.Cfg.mk none St.reject
      (Function.update (stks (b :: bs) o cs) Stk.inp bs)) = _
  rw [upd_inp]
  rfl

theorem step_flag_cons (L : Λ) (hL : M L = flagStmt) (s : St) (bs o : List Bool)
    (cs : Ctr → List Unit) (t : List Unit) (h : cs .flag = () :: t) :
    TM2.step M (cfg s L bs o cs)
      = some (hlt .accept bs o (Function.update cs .flag t)) := by
  have hcs : stks bs o cs (Stk.ctr Ctr.flag) = () :: t := h
  show some (TM2.stepAux (M L) s (stks bs o cs)) = _
  rw [hL, flagStmt]
  simp only [TM2.stepAux, hcs, List.head?_cons, List.tail_cons]
  rw [upd_ctr]
  rfl

theorem step_flag_nil (L : Λ) (hL : M L = flagStmt) (s : St) (bs o : List Bool)
    (cs : Ctr → List Unit) (h : cs .flag = []) :
    TM2.step M (cfg s L bs o cs) = some (hlt .reject bs o cs) := by
  have hcs : stks bs o cs (Stk.ctr Ctr.flag) = [] := h
  show some (TM2.stepAux (M L) s (stks bs o cs)) = _
  rw [hL, flagStmt]
  simp only [TM2.stepAux, hcs, List.head?_nil, List.tail_nil]
  rw [upd_ctr, ctr_eq_self cs .flag h]
  rfl

end Steps

end Silmaril.Proofs.Computability.Pds.Work
