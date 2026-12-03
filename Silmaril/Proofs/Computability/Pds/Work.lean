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

/-! ## The stages, with exact counts and frames

Each run theorem says what the stage does to the two stacks it touches and that it **leaves
every other stack alone** — the frame property the validator's composition needs. -/

section Stages

variable {Λ : Type} {M : Λ → TM2.Stmt alph Λ St}

/-- A counter state equality, componentwise. -/
theorem ctr_ext {cs cs' : Ctr → List Unit} (h : ∀ d, cs d = cs' d) : cs = cs' := funext h

/-- **Copying a tally**: `n` ticks move in exactly `n + 1` transitions, the source is emptied,
and no other stack changes. -/
theorem copy_run {L cont : Λ} {src dst : Ctr} (hL : M L = copyStmt src dst L cont)
    (hne : dst ≠ src) :
    ∀ (n : Nat) (s : St) (bs o : List Bool) (cs : Ctr → List Unit),
      cs src = List.replicate n () →
        RunsTo M (n + 1) (cfg s L bs o cs)
          (cfg .start cont bs o
            (Function.update (Function.update cs src []) dst
              (List.replicate n () ++ cs dst))) := by
  intro n
  induction n with
  | zero =>
    intro s bs o cs h
    have hst : Function.update (Function.update cs src []) dst
        (List.replicate 0 () ++ cs dst) = cs := by
      funext d
      simp only [Function.update_apply, List.replicate_zero, List.nil_append]
      split_ifs <;> simp_all
    rw [hst]
    exact RunsTo.one (step_copy_nil L src dst L cont hL s bs o cs h)
  | succ n ih =>
    intro s bs o cs h
    have hcons : cs src = () :: List.replicate n () := by rw [h, List.replicate_succ]
    have hstep := step_copy_cons L src dst L cont hL hne s bs o cs _ hcons
    have hsrc' : Function.update (Function.update cs src (List.replicate n ())) dst
        (() :: cs dst) src = List.replicate n () := by
      rw [Function.update_of_ne (Ne.symm hne), Function.update_self]
    have hrest := ih .start bs o _ hsrc'
    have hst : Function.update (Function.update
          (Function.update (Function.update cs src (List.replicate n ())) dst (() :: cs dst))
          src []) dst
            (List.replicate n () ++ Function.update
              (Function.update cs src (List.replicate n ())) dst (() :: cs dst) dst)
        = Function.update (Function.update cs src []) dst
            (List.replicate (n + 1) () ++ cs dst) := by
      funext d
      simp only [Function.update_apply]
      split_ifs <;> simp_all [List.replicate_succ] <;>
        exact Machine.unit_list_eq _ _ (by
          simp only [List.length_append, List.length_cons, List.length_replicate]
          omega)
    rw [hst] at hrest
    have h2 := RunsTo.trans (RunsTo.one hstep) hrest
    have hc : 1 + (n + 1) = n + 1 + 1 := by omega
    rw [hc] at h2
    exact h2

/-- **Duplicating a tally**: `n` ticks become `n` on each of two counters, in exactly `n + 1`
transitions. -/
theorem dup_run {L cont : Λ} {src d₁ d₂ : Ctr} (hL : M L = dupStmt src d₁ d₂ L cont)
    (h1 : d₁ ≠ src) (h2 : d₂ ≠ src) (h12 : d₂ ≠ d₁) :
    ∀ (n : Nat) (s : St) (bs o : List Bool) (cs : Ctr → List Unit),
      cs src = List.replicate n () →
        RunsTo M (n + 1) (cfg s L bs o cs)
          (cfg .start cont bs o
            (Function.update (Function.update (Function.update cs src []) d₁
              (List.replicate n () ++ cs d₁)) d₂ (List.replicate n () ++ cs d₂))) := by
  intro n
  induction n with
  | zero =>
    intro s bs o cs h
    have hst : Function.update (Function.update (Function.update cs src []) d₁
        (List.replicate 0 () ++ cs d₁)) d₂ (List.replicate 0 () ++ cs d₂) = cs := by
      funext d
      simp only [Function.update_apply, List.replicate_zero, List.nil_append]
      split_ifs <;> simp_all
    rw [hst]
    exact RunsTo.one (step_dup_nil L src d₁ d₂ L cont hL s bs o cs h)
  | succ n ih =>
    intro s bs o cs h
    have hcons : cs src = () :: List.replicate n () := by rw [h, List.replicate_succ]
    have hstep := step_dup_cons L src d₁ d₂ L cont hL h1 h2 h12 s bs o cs _ hcons
    have hsrc' : Function.update (Function.update (Function.update cs src
        (List.replicate n ())) d₁ (() :: cs d₁)) d₂ (() :: cs d₂) src
          = List.replicate n () := by
      rw [Function.update_of_ne (Ne.symm h2), Function.update_of_ne (Ne.symm h1),
        Function.update_self]
    have hrest := ih .start bs o _ hsrc'
    have hst : Function.update (Function.update (Function.update
          (Function.update (Function.update (Function.update cs src (List.replicate n ())) d₁
            (() :: cs d₁)) d₂ (() :: cs d₂)) src []) d₁
              (List.replicate n () ++ Function.update (Function.update
                (Function.update cs src (List.replicate n ())) d₁ (() :: cs d₁)) d₂
                  (() :: cs d₂) d₁)) d₂
                (List.replicate n () ++ Function.update (Function.update
                  (Function.update cs src (List.replicate n ())) d₁ (() :: cs d₁)) d₂
                    (() :: cs d₂) d₂)
        = Function.update (Function.update (Function.update cs src []) d₁
            (List.replicate (n + 1) () ++ cs d₁)) d₂
              (List.replicate (n + 1) () ++ cs d₂) := by
      funext d
      simp only [Function.update_apply]
      split_ifs <;> simp_all [List.replicate_succ] <;>
        exact Machine.unit_list_eq _ _ (by
          simp only [List.length_append, List.length_cons, List.length_replicate]
          omega)
    rw [hst] at hrest
    have h3 := RunsTo.trans (RunsTo.one hstep) hrest
    have hc : 1 + (n + 1) = n + 1 + 1 := by omega
    rw [hc] at h3
    exact h3

/-- **Clearing a counter**: `n + 1` transitions, nothing else touched. -/
theorem clear_run {L cont : Λ} {d : Ctr} (hL : M L = clearStmt d L cont) :
    ∀ (n : Nat) (s : St) (bs o : List Bool) (cs : Ctr → List Unit),
      cs d = List.replicate n () →
        RunsTo M (n + 1) (cfg s L bs o cs)
          (cfg .start cont bs o (Function.update cs d [])) := by
  intro n
  induction n with
  | zero =>
    intro s bs o cs h
    rw [ctr_eq_self cs d h]
    exact RunsTo.one (step_clear_nil L d L cont hL s bs o cs h)
  | succ n ih =>
    intro s bs o cs h
    have hcons : cs d = () :: List.replicate n () := by rw [h, List.replicate_succ]
    have hstep := step_clear_cons L d L cont hL s bs o cs _ hcons
    have hrest := ih .start bs o _ (Function.update_self d _ cs)
    rw [ctr_idem] at hrest
    have h2 := RunsTo.trans (RunsTo.one hstep) hrest
    have hc : 1 + (n + 1) = n + 1 + 1 := by omega
    rw [hc] at h2
    exact h2

/-- **Equal tallies compare equal**: both counters are emptied in exactly `n + 1`
transitions. -/
theorem eq_run_eq {L eqL neqL : Λ} {a b : Ctr} (hL : M L = eqStmt a b L eqL neqL)
    (hab : b ≠ a) :
    ∀ (n : Nat) (s : St) (bs o : List Bool) (cs : Ctr → List Unit),
      cs a = List.replicate n () → cs b = List.replicate n () →
        RunsTo M (n + 1) (cfg s L bs o cs)
          (cfg .start eqL bs o (Function.update (Function.update cs a []) b [])) := by
  intro n
  induction n with
  | zero =>
    intro s bs o cs ha hb
    have hst : Function.update (Function.update cs a []) b [] = cs := by
      funext d
      simp only [Function.update_apply]
      split_ifs <;> simp_all
    rw [hst]
    exact RunsTo.one (step_eq_aEmpty_bEmpty L a b L eqL neqL hL s bs o cs ha hb)
  | succ n ih =>
    intro s bs o cs ha hb
    have hca : cs a = () :: List.replicate n () := by rw [ha, List.replicate_succ]
    have hcb : Function.update cs a (List.replicate n ()) b = () :: List.replicate n () := by
      rw [Function.update_of_ne hab, hb, List.replicate_succ]
    have hstep := step_eq_both L a b L eqL neqL hL s bs o cs _ _ hca hcb
    have ha' : Function.update (Function.update cs a (List.replicate n ())) b
        (List.replicate n ()) a = List.replicate n () := by
      rw [Function.update_of_ne (Ne.symm hab), Function.update_self]
    have hb' : Function.update (Function.update cs a (List.replicate n ())) b
        (List.replicate n ()) b = List.replicate n () := Function.update_self b _ _
    have hrest := ih .start bs o _ ha' hb'
    have hst : Function.update (Function.update (Function.update
          (Function.update cs a (List.replicate n ())) b (List.replicate n ())) a []) b []
        = Function.update (Function.update cs a []) b [] := by
      funext d
      simp only [Function.update_apply]
      split_ifs <;> rfl
    rw [hst] at hrest
    have h2 := RunsTo.trans (RunsTo.one hstep) hrest
    have hc : 1 + (n + 1) = n + 1 + 1 := by omega
    rw [hc] at h2
    exact h2

/-- **Unequal tallies compare unequal**: the machine reaches the mismatch label within
`min + 1` transitions, with both counters no higher than they started — enough for the clears
that follow. -/
theorem eq_run_ne {L eqL neqL : Λ} {a b : Ctr} (hL : M L = eqStmt a b L eqL neqL)
    (hab : b ≠ a) :
    ∀ (na nb : Nat), na ≠ nb → ∀ (s : St) (bs o : List Bool) (cs : Ctr → List Unit),
      cs a = List.replicate na () → cs b = List.replicate nb () →
        ∃ (j : Nat) (ya yb : List Unit), j ≤ min na nb + 1 ∧
          RunsTo M j (cfg s L bs o cs)
            (cfg .start neqL bs o (Function.update (Function.update cs a ya) b yb)) := by
  intro na
  induction na with
  | zero =>
    intro nb hne s bs o cs ha hb
    match nb, hne with
    | 0, hne => exact absurd rfl hne
    | m + 1, _ =>
      have hcb : cs b = () :: List.replicate m () := by rw [hb, List.replicate_succ]
      have hstep := step_eq_aEmpty_bCons L a b L eqL neqL hL s bs o cs _ ha hcb
      refine ⟨1, [], List.replicate m (), by simp, ?_⟩
      have hst : Function.update cs b (List.replicate m ())
          = Function.update (Function.update cs a []) b (List.replicate m ()) := by
        funext d
        simp only [Function.update_apply]
        split_ifs <;> simp_all
      rw [← hst]
      exact RunsTo.one hstep
  | succ k ih =>
    intro nb hne s bs o cs ha hb
    have hca : cs a = () :: List.replicate k () := by rw [ha, List.replicate_succ]
    match nb with
    | 0 =>
      have hcb : Function.update cs a (List.replicate k ()) b = [] := by
        rw [Function.update_of_ne hab, hb, List.replicate_zero]
      have hstep := step_eq_aCons_bEmpty L a b L eqL neqL hL s bs o cs _ hca hcb
      refine ⟨1, List.replicate k (), [], by simp, ?_⟩
      have hst : Function.update cs a (List.replicate k ())
          = Function.update (Function.update cs a (List.replicate k ())) b [] := by
        funext d
        simp only [Function.update_apply]
        split_ifs <;> simp_all
      rw [← hst]
      exact RunsTo.one hstep
    | m + 1 =>
      have hkm : k ≠ m := by omega
      have hcb : Function.update cs a (List.replicate k ()) b = () :: List.replicate m () := by
        rw [Function.update_of_ne hab, hb, List.replicate_succ]
      have hstep := step_eq_both L a b L eqL neqL hL s bs o cs _ _ hca hcb
      have ha' : Function.update (Function.update cs a (List.replicate k ())) b
          (List.replicate m ()) a = List.replicate k () := by
        rw [Function.update_of_ne (Ne.symm hab), Function.update_self]
      have hb' : Function.update (Function.update cs a (List.replicate k ())) b
          (List.replicate m ()) b = List.replicate m () := Function.update_self b _ _
      obtain ⟨j, ya, yb, hj, hrun⟩ := ih m hkm .start bs o _ ha' hb'
      refine ⟨1 + j, ya, yb, by omega, ?_⟩
      have hst : Function.update (Function.update (Function.update
            (Function.update cs a (List.replicate k ())) b (List.replicate m ())) a ya) b yb
          = Function.update (Function.update cs a ya) b yb := by
        funext d
        simp only [Function.update_apply]
        split_ifs <;> rfl
      rw [hst] at hrun
      exact RunsTo.trans (RunsTo.one hstep) hrun

/-- **Restoring the input**: the echoed output moves back onto the input stack in exactly
`|out| + 1` transitions, in its original order, with the counters untouched. -/
theorem restore_run {L cont : Λ} (hL : M L = restoreStmt L cont) :
    ∀ (o : List Bool) (s : St) (bs : List Bool) (cs : Ctr → List Unit),
      RunsTo M (o.length + 1) (cfg s L bs o cs)
        (cfg .start cont (o.reverse ++ bs) [] cs) := by
  intro o
  induction o with
  | nil =>
    intro s bs cs
    simpa using RunsTo.one (step_restore_nil L L cont hL s bs cs)
  | cons b o ih =>
    intro s bs cs
    have hstep := step_restore_cons L L cont hL s bs b o cs
    have hrest := ih (.got b) (b :: bs) cs
    have h2 := RunsTo.trans (RunsTo.one hstep) hrest
    have hc : 1 + (o.length + 1) = (b :: o).length + 1 := by simp; omega
    rw [hc] at h2
    have hrev : o.reverse ++ (b :: bs) = (b :: o).reverse ++ bs := by simp
    rw [hrev] at h2
    exact h2

/-- **Reading a serialized state into tallies**: exactly `2 * index + 4` transitions — one per
bit — leaving the index on `dNum`, the tag on `dTag`, the consumed bits reversed on the output
stack, and the suffix unread. -/
theorem stateTally_run {T1 T2 N1 N2 cont : Λ} {dTag dNum : Ctr}
    (h1 : M T1 = pairFirst T2) (h2 : M T2 = tagSecondTally dTag N1 N1)
    (h3 : M N1 = pairFirst N2) (h4 : M N2 = numSecondCtr dNum N1 cont) (hne : dNum ≠ dTag)
    (x : Nat ⊕ Nat) (bs o : List Bool) (cs : Ctr → List Unit) :
    RunsTo M (2 * idxOf x + 4) (cfg .start T1 (encStateB x ++ bs) o cs)
      (cfg .start cont bs ((encStateB x).reverse ++ o)
        (Function.update (Function.update cs dTag (List.replicate (tagOf x) () ++ cs dTag))
          dNum (List.replicate (idxOf x) () ++ cs dNum))) := by
  cases x with
  | inl i =>
    have hbits : encStateB (Sum.inl i) ++ bs = true :: false :: (encNum i ++ bs) := by
      simp [encStateB, encTag, encNum]
    have hout : (encStateB (Sum.inl i)).reverse ++ o
        = (encNum i).reverse ++ (false :: true :: o) := by
      simp [encStateB, encTag, List.reverse_append]
    have hst : Function.update (Function.update cs dTag
          (List.replicate (tagOf (Sum.inl i)) () ++ cs dTag)) dNum
            (List.replicate (idxOf (Sum.inl i)) () ++ cs dNum)
        = Function.update cs dNum (List.replicate i () ++ cs dNum) := by
      simp only [tagOf, idxOf, List.replicate_zero, List.nil_append, Function.update_eq_self]
    rw [hbits, hout, hst]
    have hstep : RunsTo M (1 + 1) (cfg .start T1 (true :: false :: (encNum i ++ bs)) o cs)
        (cfg .start N1 (encNum i ++ bs) (false :: true :: o) cs) :=
      RunsTo.trans (RunsTo.one (step_pairFirst_cons T1 T2 h1 .start true _ o cs))
        (RunsTo.one (step_tagTally_left T2 dTag N1 N1 h2 _ (true :: o) cs))
    have hnum := numCtr_run (d := dNum) h3 h4 i bs (false :: true :: o) cs
    have h5 := RunsTo.trans hstep hnum
    have hc : 1 + 1 + (2 * i + 2) = 2 * idxOf (Sum.inl i) + 4 := by
      simp only [idxOf]
      omega
    rw [hc] at h5
    exact h5
  | inr j =>
    have hbits : encStateB (Sum.inr j) ++ bs = true :: true :: (encNum j ++ bs) := by
      simp [encStateB, encTag, encNum]
    have hout : (encStateB (Sum.inr j)).reverse ++ o
        = (encNum j).reverse ++ (true :: true :: o) := by
      simp [encStateB, encTag, List.reverse_append]
    rw [hbits, hout]
    have hstep : RunsTo M (1 + 1) (cfg .start T1 (true :: true :: (encNum j ++ bs)) o cs)
        (cfg .start N1 (encNum j ++ bs) (true :: true :: o)
          (Function.update cs dTag (() :: cs dTag))) :=
      RunsTo.trans (RunsTo.one (step_pairFirst_cons T1 T2 h1 .start true _ o cs))
        (RunsTo.one (step_tagTally_right T2 dTag N1 N1 h2 _ (true :: o) cs))
    have hnum := numCtr_run (d := dNum) h3 h4 j bs (true :: true :: o)
      (Function.update cs dTag (() :: cs dTag))
    have hst : Function.update (Function.update cs dTag (() :: cs dTag)) dNum
          (List.replicate j () ++ Function.update cs dTag (() :: cs dTag) dNum)
        = Function.update (Function.update cs dTag
            (List.replicate (tagOf (Sum.inr j)) () ++ cs dTag)) dNum
              (List.replicate (idxOf (Sum.inr j)) () ++ cs dNum) := by
      rw [Function.update_of_ne hne]
      simp only [tagOf, idxOf, List.replicate_succ, List.replicate_zero, List.nil_append,
        List.cons_append]
    rw [hst] at hnum
    have h5 := RunsTo.trans hstep hnum
    have hc : 1 + 1 + (2 * j + 2) = 2 * idxOf (Sum.inr j) + 4 := by
      simp only [idxOf]
      omega
    rw [hc] at h5
    exact h5

end Stages

end Silmaril.Proofs.Computability.Pds.Work
