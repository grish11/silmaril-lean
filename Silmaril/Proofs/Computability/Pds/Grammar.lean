module

public import Silmaril.Computability.Pds.Grammar.Defs
public import Silmaril.Proofs.Computability.Pds.Schema

public section

namespace Silmaril.Proofs.Computability.Pds.Grammar

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Stage
open Silmaril.Computability.Pds.Grammar
open Turing

/-! ## The stacks -/

theorem upd_inp (bs bs' : List Bool) (o : List Bool) (cs : Ctr → List Unit) :
    Function.update (stks bs o cs) Stk.inp bs' = stks bs' o cs := by
  funext k
  cases k with
  | inp =>
    show (if h : Stk.inp = Stk.inp then _ else _) = _
    simp [stks]
  | out =>
    show (if h : Stk.out = Stk.inp then _ else _) = _
    simp [stks]
  | ctr d =>
    show (if h : Stk.ctr d = Stk.inp then _ else _) = _
    simp [stks]

theorem upd_out (bs : List Bool) (o o' : List Bool) (cs : Ctr → List Unit) :
    Function.update (stks bs o cs) Stk.out o' = stks bs o' cs := by
  funext k
  cases k with
  | inp =>
    show (if h : Stk.inp = Stk.out then _ else _) = _
    simp [stks]
  | out =>
    show (if h : Stk.out = Stk.out then _ else _) = _
    simp [stks]
  | ctr d =>
    show (if h : Stk.ctr d = Stk.out then _ else _) = _
    simp [stks]

theorem upd_ctr (bs : List Bool) (o : List Bool) (cs : Ctr → List Unit) (d : Ctr)
    (v : List Unit) :
    Function.update (stks bs o cs) (Stk.ctr d) v = stks bs o (Function.update cs d v) := by
  funext k
  cases k with
  | inp =>
    show (if h : Stk.inp = Stk.ctr d then _ else _) = _
    simp [stks]
  | out =>
    show (if h : Stk.out = Stk.ctr d then _ else _) = _
    simp [stks]
  | ctr d' =>
    show (if h : Stk.ctr d' = Stk.ctr d then _ else _) = _
    by_cases h : d' = d
    · subst h
      simp [stks]
    · simp [stks, h]

/-! ## The counters -/

theorem ctr_self (cs : Ctr → List Unit) (d : Ctr) (v : List Unit) :
    Function.update cs d v d = v := Function.update_self d v cs

theorem ctr_idem (cs : Ctr → List Unit) (d : Ctr) (v w : List Unit) :
    Function.update (Function.update cs d v) d w = Function.update cs d w := by
  simp [Function.update_idem]

theorem ctr_eq_self (cs : Ctr → List Unit) (d : Ctr) (h : cs d = []) :
    Function.update cs d [] = cs := by
  funext x
  by_cases hx : x = d
  · subst hx
    rw [ctr_self]
    exact h.symm
  · exact Function.update_of_ne hx _ _

/-! ## The transitions of the emitted statements

Each proved once, against a hypothesis of the form `M L = pairFirst next`, for an arbitrary
machine over these stacks. -/

section Steps

variable {Λ : Type} {M : Λ → TM2.Stmt alph Λ St}

theorem step_pairFirst_cons (L next : Λ) (hL : M L = pairFirst next) (s : St) (b : Bool)
    (bs : List Bool) (o : List Bool) (cs : Ctr → List Unit) :
    TM2.step M (cfg s L (b :: bs) o cs) = some (cfg (.got b) next bs (b :: o) cs) := by
  show some (TM2.stepAux (M L) s (stks (b :: bs) o cs)) = _
  rw [hL]
  show some (TM2.Cfg.mk (some next) (St.got b)
      (Function.update (Function.update (stks (b :: bs) o cs) Stk.inp bs) Stk.out
        (b :: o))) = _
  rw [upd_inp, upd_out]
  rfl

theorem step_pairFirst_nil (L next : Λ) (hL : M L = pairFirst next) (s : St) (o : List Bool)
    (cs : Ctr → List Unit) :
    TM2.step M (cfg s L [] o cs) = some (hlt .reject [] o cs) := by
  show some (TM2.stepAux (M L) s (stks [] o cs)) = _
  rw [hL]
  show some (TM2.Cfg.mk none St.reject
      (Function.update (stks ([] : List Bool) o cs) Stk.inp [])) = _
  rw [upd_inp]
  rfl

theorem step_numSecond_unit (L again cont : Λ) (hL : M L = numSecond again cont)
    (bs : List Bool) (o : List Bool) (cs : Ctr → List Unit) :
    TM2.step M (cfg (.got false) L (false :: bs) o cs)
      = some (cfg .start again bs (false :: o) cs) := by
  show some (TM2.stepAux (M L) (St.got false) (stks (false :: bs) o cs)) = _
  rw [hL]
  show some (TM2.Cfg.mk (some again) St.start
      (Function.update (Function.update (stks (false :: bs) o cs) Stk.inp bs) Stk.out
        (false :: o))) = _
  rw [upd_inp, upd_out]
  rfl

theorem step_numSecond_term (L again cont : Λ) (hL : M L = numSecond again cont)
    (bs : List Bool) (o : List Bool) (cs : Ctr → List Unit) :
    TM2.step M (cfg (.got false) L (true :: bs) o cs)
      = some (cfg .start cont bs (true :: o) cs) := by
  show some (TM2.stepAux (M L) (St.got false) (stks (true :: bs) o cs)) = _
  rw [hL]
  show some (TM2.Cfg.mk (some cont) St.start
      (Function.update (Function.update (stks (true :: bs) o cs) Stk.inp bs) Stk.out
        (true :: o))) = _
  rw [upd_inp, upd_out]
  rfl

theorem step_numSecond_nil (L again cont : Λ) (hL : M L = numSecond again cont) (b : Bool)
    (o : List Bool) (cs : Ctr → List Unit) :
    TM2.step M (cfg (.got b) L [] o cs) = some (hlt .reject [] o cs) := by
  show some (TM2.stepAux (M L) (St.got b) (stks [] o cs)) = _
  rw [hL]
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

theorem step_numSecond_bad (L again cont : Λ) (hL : M L = numSecond again cont) (b : Bool)
    (bs : List Bool) (o : List Bool) (cs : Ctr → List Unit) :
    TM2.step M (cfg (.got true) L (b :: bs) o cs) = some (hlt .reject bs o cs) := by
  show some (TM2.stepAux (M L) (St.got true) (stks (b :: bs) o cs)) = _
  rw [hL]
  show some (TM2.Cfg.mk none St.reject
      (Function.update (stks (b :: bs) o cs) Stk.inp bs)) = _
  rw [upd_inp]
  rfl

theorem step_numSecondCtr_unit (L again cont : Λ) (d : Ctr)
    (hL : M L = numSecondCtr d again cont) (bs : List Bool) (o : List Bool)
    (cs : Ctr → List Unit) :
    TM2.step M (cfg (.got false) L (false :: bs) o cs)
      = some (cfg .start again bs (false :: o) (Function.update cs d (() :: cs d))) := by
  show some (TM2.stepAux (M L) (St.got false) (stks (false :: bs) o cs)) = _
  rw [hL]
  show some (TM2.Cfg.mk (some again) St.start
      (Function.update (Function.update (Function.update (stks (false :: bs) o cs) Stk.inp bs)
        Stk.out (false :: o)) (Stk.ctr d) (() :: cs d))) = _
  rw [upd_inp, upd_out, upd_ctr]
  rfl

theorem step_numSecondCtr_term (L again cont : Λ) (d : Ctr)
    (hL : M L = numSecondCtr d again cont) (bs : List Bool) (o : List Bool)
    (cs : Ctr → List Unit) :
    TM2.step M (cfg (.got false) L (true :: bs) o cs)
      = some (cfg .start cont bs (true :: o) cs) := by
  show some (TM2.stepAux (M L) (St.got false) (stks (true :: bs) o cs)) = _
  rw [hL]
  show some (TM2.Cfg.mk (some cont) St.start
      (Function.update (Function.update (stks (true :: bs) o cs) Stk.inp bs) Stk.out
        (true :: o))) = _
  rw [upd_inp, upd_out]
  rfl

theorem step_numSecondCtr_nil (L again cont : Λ) (d : Ctr)
    (hL : M L = numSecondCtr d again cont) (b : Bool) (o : List Bool)
    (cs : Ctr → List Unit) :
    TM2.step M (cfg (.got b) L [] o cs) = some (hlt .reject [] o cs) := by
  show some (TM2.stepAux (M L) (St.got b) (stks [] o cs)) = _
  rw [hL]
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

theorem step_numSecondCtr_bad (L again cont : Λ) (d : Ctr)
    (hL : M L = numSecondCtr d again cont) (b : Bool) (bs : List Bool) (o : List Bool)
    (cs : Ctr → List Unit) :
    TM2.step M (cfg (.got true) L (b :: bs) o cs) = some (hlt .reject bs o cs) := by
  show some (TM2.stepAux (M L) (St.got true) (stks (b :: bs) o cs)) = _
  rw [hL]
  show some (TM2.Cfg.mk none St.reject
      (Function.update (stks (b :: bs) o cs) Stk.inp bs)) = _
  rw [upd_inp]
  rfl

theorem step_loopCtr_cons (L el cont : Λ) (d : Ctr) (hL : M L = loopCtr d el cont) (s : St)
    (bs : List Bool) (o : List Bool) (cs : Ctr → List Unit) (t : List Unit)
    (h : cs d = () :: t) :
    TM2.step M (cfg s L bs o cs) = some (cfg .start el bs o (Function.update cs d t)) := by
  have hcs : stks bs o cs (Stk.ctr d) = () :: t := h
  show some (TM2.stepAux (M L) s (stks bs o cs)) = _
  rw [hL, loopCtr]
  simp only [TM2.stepAux, hcs, List.head?_cons, List.tail_cons]
  rw [upd_ctr]
  rfl

theorem step_loopCtr_nil (L el cont : Λ) (d : Ctr) (hL : M L = loopCtr d el cont) (s : St)
    (bs : List Bool) (o : List Bool) (cs : Ctr → List Unit) (h : cs d = []) :
    TM2.step M (cfg s L bs o cs) = some (cfg .start cont bs o cs) := by
  have hcs : stks bs o cs (Stk.ctr d) = [] := h
  show some (TM2.stepAux (M L) s (stks bs o cs)) = _
  rw [hL, loopCtr]
  simp only [TM2.stepAux, hcs, List.head?_nil, List.tail_nil, beq_self_eq_true]
  rw [upd_ctr, ctr_eq_self cs d h]
  rfl

theorem step_tagSecond_left (L left right : Λ) (hL : M L = tagSecond left right)
    (bs : List Bool) (o : List Bool) (cs : Ctr → List Unit) :
    TM2.step M (cfg (.got true) L (false :: bs) o cs)
      = some (cfg .start left bs (false :: o) cs) := by
  show some (TM2.stepAux (M L) (St.got true) (stks (false :: bs) o cs)) = _
  rw [hL]
  show some (TM2.Cfg.mk (some left) St.start
      (Function.update (Function.update (stks (false :: bs) o cs) Stk.inp bs) Stk.out
        (false :: o))) = _
  rw [upd_inp, upd_out]
  rfl

theorem step_tagSecond_right (L left right : Λ) (hL : M L = tagSecond left right)
    (bs : List Bool) (o : List Bool) (cs : Ctr → List Unit) :
    TM2.step M (cfg (.got true) L (true :: bs) o cs)
      = some (cfg .start right bs (true :: o) cs) := by
  show some (TM2.stepAux (M L) (St.got true) (stks (true :: bs) o cs)) = _
  rw [hL]
  show some (TM2.Cfg.mk (some right) St.start
      (Function.update (Function.update (stks (true :: bs) o cs) Stk.inp bs) Stk.out
        (true :: o))) = _
  rw [upd_inp, upd_out]
  rfl

theorem step_tagSecond_nil (L left right : Λ) (hL : M L = tagSecond left right) (b : Bool)
    (o : List Bool) (cs : Ctr → List Unit) :
    TM2.step M (cfg (.got b) L [] o cs) = some (hlt .reject [] o cs) := by
  show some (TM2.stepAux (M L) (St.got b) (stks [] o cs)) = _
  rw [hL]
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

theorem step_tagSecond_bad (L left right : Λ) (hL : M L = tagSecond left right) (b : Bool)
    (bs : List Bool) (o : List Bool) (cs : Ctr → List Unit) :
    TM2.step M (cfg (.got false) L (b :: bs) o cs) = some (hlt .reject bs o cs) := by
  show some (TM2.stepAux (M L) (St.got false) (stks (b :: bs) o cs)) = _
  rw [hL]
  show some (TM2.Cfg.mk none St.reject
      (Function.update (stks (b :: bs) o cs) Stk.inp bs)) = _
  rw [upd_inp]
  rfl

theorem step_finish_nil (L : Λ) (hL : M L = finishStmt) (s : St) (o : List Bool)
    (cs : Ctr → List Unit) :
    TM2.step M (cfg s L [] o cs) = some (hlt .accept [] o cs) := by
  show some (TM2.stepAux (M L) s (stks [] o cs)) = _
  rw [hL]
  show some (TM2.Cfg.mk none St.accept
      (Function.update (stks ([] : List Bool) o cs) Stk.inp [])) = _
  rw [upd_inp]
  rfl

theorem step_finish_cons (L : Λ) (hL : M L = finishStmt) (s : St) (b : Bool)
    (bs : List Bool) (o : List Bool) (cs : Ctr → List Unit) :
    TM2.step M (cfg s L (b :: bs) o cs) = some (hlt .reject bs o cs) := by
  show some (TM2.stepAux (M L) s (stks (b :: bs) o cs)) = _
  rw [hL]
  show some (TM2.Cfg.mk none St.reject
      (Function.update (stks (b :: bs) o cs) Stk.inp bs)) = _
  rw [upd_inp]
  rfl

theorem halted_hlt (s : St) (bs : List Bool) (o : List Bool) (cs : Ctr → List Unit) :
    Halted M (hlt s bs o cs) := rfl

theorem accepts_hlt (s : St) (bs : List Bool) (o : List Bool) (cs : Ctr → List Unit) :
    accepts (Λ := Λ) (hlt s bs o cs) = (s == St.accept) := rfl

end Steps

end Silmaril.Proofs.Computability.Pds.Grammar
