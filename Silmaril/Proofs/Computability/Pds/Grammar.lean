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

/-! ## Data lemmas about the shapes -/

theorem length_encNum (m : Nat) : (encNum m).length = 2 * m + 2 :=
  Silmaril.Proofs.Computability.Pds.Schema.length_numBits m

theorem encNum_eq (m : Nat) :
    encNum m = tokensBits (List.replicate m Tok.u) ++ [false, true] :=
  Silmaril.Computability.Pds.ListStage.numBits_eq m

theorem specNum_sound (bs : List Bool) (m : Nat) (rest : List Bool)
    (h : specNum bs = some (m, rest)) : bs = encNum m ++ rest :=
  Silmaril.Proofs.Computability.Pds.ListStage.decNatBits_sound bs.length bs le_rfl m rest h

theorem decCountB_length {α : Type} (D : List Bool → Option (α × List Bool)) :
    ∀ (n : Nat) (bs : List Bool) (as : List α) (rest : List Bool),
      decCountB D n bs = some (as, rest) → as.length = n := by
  intro n
  induction n with
  | zero =>
    intro bs as rest h
    rw [decCountB] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    rfl
  | succ n ih =>
    intro bs as rest h
    rw [decCountB] at h
    cases hd : D bs with
    | none => simp [hd] at h
    | some p =>
      simp only [hd] at h
      cases hc : decCountB D n p.2 with
      | none => simp [hc] at h
      | some q =>
        simp only [hc, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1, List.length_cons, ih p.2 q.1 q.2 hc]

theorem decCountB_sound {α : Type} (D : List Bool → Option (α × List Bool))
    (e : α → List Bool) (hD : ∀ a bs rest, D bs = some (a, rest) → bs = e a ++ rest) :
    ∀ (n : Nat) (bs : List Bool) (as : List α) (rest : List Bool),
      decCountB D n bs = some (as, rest) → bs = as.flatMap e ++ rest := by
  intro n
  induction n with
  | zero =>
    intro bs as rest h
    rw [decCountB] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1, ← h.2]
    simp
  | succ n ih =>
    intro bs as rest h
    rw [decCountB] at h
    cases hd : D bs with
    | none => simp [hd] at h
    | some p =>
      simp only [hd] at h
      cases hc : decCountB D n p.2 with
      | none => simp [hc] at h
      | some q =>
        simp only [hc, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1, ← h.2, List.flatMap_cons, List.append_assoc, ← ih p.2 q.1 q.2 hc]
        exact hD p.1 bs p.2 hd

theorem elemsCost_le {α : Type} (c : α → Nat) (e : α → List Bool)
    (hc : ∀ a, c a ≤ 2 * (e a).length) :
    ∀ as : List α, elemsCost c as ≤ 2 * (as.flatMap e).length + as.length := by
  intro as
  induction as with
  | nil => simp [elemsCost]
  | cons a as ih =>
    rw [elemsCost, List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := hc a
    omega

/-! ## The unary atom -/

section Unary

variable {Λ : Type} {M : Λ → TM2.Stmt alph Λ St} {L1 L2 cont : Λ}

theorem num_ticks (h1 : M L1 = pairFirst L2) (h2 : M L2 = numSecond L1 cont) :
    ∀ (m : Nat) (bs : List Bool) (o : List Bool) (cs : Ctr → List Unit),
      RunsTo M (2 * m) (cfg .start L1 (tokensBits (List.replicate m Tok.u) ++ bs) o cs)
        (cfg .start L1 bs ((tokensBits (List.replicate m Tok.u)).reverse ++ o) cs) := by
  intro m
  induction m with
  | zero =>
    intro bs o cs
    simpa [tokensBits] using RunsTo.refl M (cfg .start L1 bs o cs)
  | succ m ih =>
    intro bs o cs
    have hbits : tokensBits (List.replicate (m + 1) Tok.u) ++ bs
        = false :: false :: (tokensBits (List.replicate m Tok.u) ++ bs) := by
      simp only [List.replicate_succ, tokensBits, List.flatMap_cons, tokenBits,
        List.cons_append, List.nil_append]
    have hout : (tokensBits (List.replicate (m + 1) Tok.u)).reverse ++ o
        = (tokensBits (List.replicate m Tok.u)).reverse ++ (false :: false :: o) := by
      simp only [List.replicate_succ, tokensBits, List.flatMap_cons, tokenBits,
        List.cons_append, List.nil_append, List.reverse_cons, List.append_assoc]
    rw [hbits, hout]
    have hstep : RunsTo M (1 + 1)
        (cfg .start L1 (false :: false :: (tokensBits (List.replicate m Tok.u) ++ bs)) o cs)
        (cfg .start L1 (tokensBits (List.replicate m Tok.u) ++ bs) (false :: false :: o)
          cs) :=
      RunsTo.trans (RunsTo.one (step_pairFirst_cons L1 L2 h1 .start false _ o cs))
        (RunsTo.one (step_numSecond_unit L2 L1 cont h2 _ (false :: o) cs))
    have h := RunsTo.trans hstep (ih bs (false :: false :: o) cs)
    have hc : 1 + 1 + 2 * m = 2 * (m + 1) := by omega
    rw [hc] at h
    exact h

/-- **The unary atom's run**: exactly `2 * m + 2` transitions to the continuation, the
consumed bits reversed on the output stack, the counters untouched. -/
theorem num_run (h1 : M L1 = pairFirst L2) (h2 : M L2 = numSecond L1 cont) (m : Nat)
    (bs : List Bool) (o : List Bool) (cs : Ctr → List Unit) :
    RunsTo M (2 * m + 2) (cfg .start L1 (encNum m ++ bs) o cs)
      (cfg .start cont bs ((encNum m).reverse ++ o) cs) := by
  have hout : (encNum m).reverse ++ o
      = true :: false :: ((tokensBits (List.replicate m Tok.u)).reverse ++ o) := by
    rw [encNum_eq]
    simp [List.reverse_append]
  rw [hout, encNum_eq, List.append_assoc]
  refine RunsTo.trans (num_ticks h1 h2 m ([false, true] ++ bs) o cs) ?_
  exact RunsTo.trans
    (RunsTo.one (step_pairFirst_cons L1 L2 h1 .start false _ _ cs))
    (RunsTo.one (step_numSecond_term L2 L1 cont h2 bs _ cs))

/-- **The unary atom's rejection**, within `|bits| + 2` transitions. -/
theorem num_fail (h1 : M L1 = pairFirst L2) (h2 : M L2 = numSecond L1 cont) :
    ∀ (k : Nat) (bs : List Bool), bs.length ≤ k → specNum bs = none →
      ∀ (o : List Bool) (cs : Ctr → List Unit),
        ∃ (j : Nat) (bs' : List Bool) (o' : List Bool) (cs' : Ctr → List Unit),
          j ≤ bs.length + 2 ∧
            RunsTo M j (cfg .start L1 bs o cs) (hlt .reject bs' o' cs') := by
  intro k
  induction k with
  | zero =>
    intro bs hlen _ o cs
    obtain rfl : bs = [] := List.length_eq_zero_iff.1 (by omega)
    exact ⟨1, _, _, _, by simp, RunsTo.one (step_pairFirst_nil L1 L2 h1 .start o cs)⟩
  | succ k ih =>
    intro bs hlen h o cs
    match bs with
    | [] => exact ⟨1, _, _, _, by simp, RunsTo.one (step_pairFirst_nil L1 L2 h1 .start o cs)⟩
    | [b] =>
      exact ⟨1 + 1, _, _, _, by simp, RunsTo.trans
        (RunsTo.one (step_pairFirst_cons L1 L2 h1 .start b [] o cs))
        (RunsTo.one (step_numSecond_nil L2 L1 cont h2 b (b :: o) cs))⟩
    | true :: b :: bs' =>
      exact ⟨1 + 1, _, _, _, by simp, RunsTo.trans
        (RunsTo.one (step_pairFirst_cons L1 L2 h1 .start true (b :: bs') o cs))
        (RunsTo.one (step_numSecond_bad L2 L1 cont h2 b bs' (true :: o) cs))⟩
    | false :: true :: bs' =>
      rw [specNum, Stage.decNatBits] at h
      exact absurd h (by simp)
    | false :: false :: bs' =>
      have h' : specNum bs' = none := by
        rw [specNum, Stage.decNatBits] at h
        cases hd : Stage.decNatBits bs' with
        | none => exact hd
        | some p => rw [hd] at h; exact absurd h (by simp)
      have hlen' : bs'.length ≤ k := by simp only [List.length_cons] at hlen; omega
      obtain ⟨j, bs'', o', cs', hj, hrun⟩ := ih bs' hlen' h' (false :: false :: o) cs
      refine ⟨1 + 1 + j, bs'', o', cs', ?_, RunsTo.trans (RunsTo.trans
        (RunsTo.one (step_pairFirst_cons L1 L2 h1 .start false (false :: bs') o cs))
        (RunsTo.one (step_numSecond_unit L2 L1 cont h2 bs' (false :: o) cs))) hrun⟩
      simp only [List.length_cons]
      omega

end Unary

/-! ## The length prefix: a unary atom that ticks a counter -/

section UnaryCtr

variable {Λ : Type} {M : Λ → TM2.Stmt alph Λ St} {L1 L2 cont : Λ} {d : Ctr}

theorem numCtr_ticks (h1 : M L1 = pairFirst L2) (h2 : M L2 = numSecondCtr d L1 cont) :
    ∀ (m : Nat) (bs : List Bool) (o : List Bool) (cs : Ctr → List Unit),
      RunsTo M (2 * m) (cfg .start L1 (tokensBits (List.replicate m Tok.u) ++ bs) o cs)
        (cfg .start L1 bs ((tokensBits (List.replicate m Tok.u)).reverse ++ o)
          (Function.update cs d (List.replicate m () ++ cs d))) := by
  intro m
  induction m with
  | zero =>
    intro bs o cs
    have hcs : Function.update cs d (List.replicate 0 () ++ cs d) = cs := by
      funext x
      by_cases hx : x = d
      · subst hx; rw [ctr_self]; simp
      · exact Function.update_of_ne hx _ _
    rw [hcs]
    simpa [tokensBits] using RunsTo.refl M (cfg .start L1 bs o cs)
  | succ m ih =>
    intro bs o cs
    have hbits : tokensBits (List.replicate (m + 1) Tok.u) ++ bs
        = false :: false :: (tokensBits (List.replicate m Tok.u) ++ bs) := by
      simp only [List.replicate_succ, tokensBits, List.flatMap_cons, tokenBits,
        List.cons_append, List.nil_append]
    have hout : (tokensBits (List.replicate (m + 1) Tok.u)).reverse ++ o
        = (tokensBits (List.replicate m Tok.u)).reverse ++ (false :: false :: o) := by
      simp only [List.replicate_succ, tokensBits, List.flatMap_cons, tokenBits,
        List.cons_append, List.nil_append, List.reverse_cons, List.append_assoc]
    rw [hbits, hout]
    have hstep : RunsTo M (1 + 1)
        (cfg .start L1 (false :: false :: (tokensBits (List.replicate m Tok.u) ++ bs)) o cs)
        (cfg .start L1 (tokensBits (List.replicate m Tok.u) ++ bs) (false :: false :: o)
          (Function.update cs d (() :: cs d))) :=
      RunsTo.trans (RunsTo.one (step_pairFirst_cons L1 L2 h1 .start false _ o cs))
        (RunsTo.one (step_numSecondCtr_unit L2 L1 cont d h2 _ (false :: o) cs))
    have h := RunsTo.trans hstep
      (ih bs (false :: false :: o) (Function.update cs d (() :: cs d)))
    have hcs : Function.update (Function.update cs d (() :: cs d)) d
          (List.replicate m () ++ Function.update cs d (() :: cs d) d)
        = Function.update cs d (List.replicate (m + 1) () ++ cs d) := by
      rw [ctr_idem, ctr_self]
      refine congrArg (Function.update cs d) ?_
      refine Machine.unit_list_eq _ _ ?_
      simp only [List.length_append, List.length_replicate, List.length_cons]
      omega
    rw [hcs] at h
    have hc : 1 + 1 + 2 * m = 2 * (m + 1) := by omega
    rw [hc] at h
    exact h

/-- **The length prefix's run**: exactly `2 * n + 2` transitions, `n` ticks pushed on the
counter, the consumed bits reversed on the output stack. -/
theorem numCtr_run (h1 : M L1 = pairFirst L2) (h2 : M L2 = numSecondCtr d L1 cont) (n : Nat)
    (bs : List Bool) (o : List Bool) (cs : Ctr → List Unit) :
    RunsTo M (2 * n + 2) (cfg .start L1 (encNum n ++ bs) o cs)
      (cfg .start cont bs ((encNum n).reverse ++ o)
        (Function.update cs d (List.replicate n () ++ cs d))) := by
  have hout : (encNum n).reverse ++ o
      = true :: false :: ((tokensBits (List.replicate n Tok.u)).reverse ++ o) := by
    rw [encNum_eq]
    simp [List.reverse_append]
  rw [hout, encNum_eq, List.append_assoc]
  refine RunsTo.trans (numCtr_ticks h1 h2 n ([false, true] ++ bs) o cs) ?_
  exact RunsTo.trans
    (RunsTo.one (step_pairFirst_cons L1 L2 h1 .start false _ _ _))
    (RunsTo.one (step_numSecondCtr_term L2 L1 cont d h2 bs _ _))

/-- **The length prefix's rejection**, within `|bits| + 2` transitions. -/
theorem numCtr_fail (h1 : M L1 = pairFirst L2) (h2 : M L2 = numSecondCtr d L1 cont) :
    ∀ (k : Nat) (bs : List Bool), bs.length ≤ k → specNum bs = none →
      ∀ (o : List Bool) (cs : Ctr → List Unit),
        ∃ (j : Nat) (bs' : List Bool) (o' : List Bool) (cs' : Ctr → List Unit),
          j ≤ bs.length + 2 ∧
            RunsTo M j (cfg .start L1 bs o cs) (hlt .reject bs' o' cs') := by
  intro k
  induction k with
  | zero =>
    intro bs hlen _ o cs
    obtain rfl : bs = [] := List.length_eq_zero_iff.1 (by omega)
    exact ⟨1, _, _, _, by simp, RunsTo.one (step_pairFirst_nil L1 L2 h1 .start o cs)⟩
  | succ k ih =>
    intro bs hlen h o cs
    match bs with
    | [] => exact ⟨1, _, _, _, by simp, RunsTo.one (step_pairFirst_nil L1 L2 h1 .start o cs)⟩
    | [b] =>
      exact ⟨1 + 1, _, _, _, by simp, RunsTo.trans
        (RunsTo.one (step_pairFirst_cons L1 L2 h1 .start b [] o cs))
        (RunsTo.one (step_numSecondCtr_nil L2 L1 cont d h2 b (b :: o) cs))⟩
    | true :: b :: bs' =>
      exact ⟨1 + 1, _, _, _, by simp, RunsTo.trans
        (RunsTo.one (step_pairFirst_cons L1 L2 h1 .start true (b :: bs') o cs))
        (RunsTo.one (step_numSecondCtr_bad L2 L1 cont d h2 b bs' (true :: o) cs))⟩
    | false :: true :: bs' =>
      rw [specNum, Stage.decNatBits] at h
      exact absurd h (by simp)
    | false :: false :: bs' =>
      have h' : specNum bs' = none := by
        rw [specNum, Stage.decNatBits] at h
        cases hd : Stage.decNatBits bs' with
        | none => exact hd
        | some p => rw [hd] at h; exact absurd h (by simp)
      have hlen' : bs'.length ≤ k := by simp only [List.length_cons] at hlen; omega
      obtain ⟨j, bs'', o', cs', hj, hrun⟩ :=
        ih bs' hlen' h' (false :: false :: o) (Function.update cs d (() :: cs d))
      refine ⟨1 + 1 + j, bs'', o', cs', ?_, RunsTo.trans (RunsTo.trans
        (RunsTo.one (step_pairFirst_cons L1 L2 h1 .start false (false :: bs') o cs))
        (RunsTo.one (step_numSecondCtr_unit L2 L1 cont d h2 bs' (false :: o) cs))) hrun⟩
      simp only [List.length_cons]
      omega

end UnaryCtr

end Silmaril.Proofs.Computability.Pds.Grammar
