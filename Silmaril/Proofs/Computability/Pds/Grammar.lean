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

/-! ## The product -/

section Prod

variable {Λ : Type} {M : Λ → TM2.Stmt alph Λ St} {α β : Type}

theorem prod_sound (A : Compiled Λ M α) (B : Compiled Λ M β) :
    ∀ (p : α × β) (bs rest : List Bool), prodSpec A.spec B.spec bs = some (p, rest) →
      bs = encProd A.enc B.enc p ++ rest := by
  intro p bs rest h
  rw [prodSpec] at h
  cases ha : A.spec bs with
  | none => simp [ha] at h
  | some u =>
    simp only [ha] at h
    cases hb : B.spec u.2 with
    | none => simp [hb] at h
    | some v =>
      simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1, ← h.2]
      simp only [encProd]
      rw [List.append_assoc, ← B.sound v.1 u.2 v.2 hb]
      exact A.sound u.1 bs u.2 ha

theorem prod_cost_le (A : Compiled Λ M α) (B : Compiled Λ M β) :
    ∀ p : α × β, costProd A.cost B.cost p ≤ 2 * (encProd A.enc B.enc p).length := by
  intro p
  simp only [costProd, encProd, List.length_append]
  have h1 := A.cost_le p.1
  have h2 := B.cost_le p.2
  omega

/-- **The product's run**: the two fields' runs chained, their costs added, the consumed bits
of both reversed on the output stack. -/
theorem prod_run (A : Compiled Λ M α) (B : Compiled Λ M β) (hAB : A.exit = B.entry) :
    ∀ (p : α × β) (bs rest : List Bool) (o : List Bool) (cs : Ctr → List Unit),
      prodSpec A.spec B.spec bs = some (p, rest) →
      (∀ d, usesOr A.uses B.uses d = true → cs d = []) →
        RunsTo M (costProd A.cost B.cost p) (cfg .start A.entry bs o cs)
          (cfg .start B.exit rest ((encProd A.enc B.enc p).reverse ++ o) cs) := by
  intro p bs rest o cs h hframe
  rw [prodSpec] at h
  cases ha : A.spec bs with
  | none => simp [ha] at h
  | some u =>
    simp only [ha] at h
    cases hb : B.spec u.2 with
    | none => simp [hb] at h
    | some v =>
      simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1, ← h.2]
      simp only [encProd, costProd, List.reverse_append]
      have hA := A.run u.1 bs u.2 o cs ha
        (fun d hd => hframe d (by simp [usesOr, hd]))
      rw [hAB] at hA
      have hB := B.run v.1 u.2 v.2 ((A.enc u.1).reverse ++ o) cs hb
        (fun d hd => hframe d (by simp [usesOr, hd]))
      have h3 := RunsTo.trans hA hB
      rw [← List.append_assoc] at h3
      exact h3

/-- **The product's rejection**: either the first field fails, or it succeeds and the second
fails after it — and the bound stays linear because the costs are. -/
theorem prod_rej (A : Compiled Λ M α) (B : Compiled Λ M β) (hAB : A.exit = B.entry) :
    ∀ (bs : List Bool) (o : List Bool) (cs : Ctr → List Unit),
      prodSpec A.spec B.spec bs = none →
      (∀ d, usesOr A.uses B.uses d = true → cs d = []) →
        ∃ (j : Nat) (bs' : List Bool) (o' : List Bool) (cs' : Ctr → List Unit),
          j ≤ 2 * bs.length + 2 ∧
            RunsTo M j (cfg .start A.entry bs o cs) (hlt .reject bs' o' cs') := by
  intro bs o cs h hframe
  rw [prodSpec] at h
  cases ha : A.spec bs with
  | none =>
    exact A.rej bs o cs ha (fun d hd => hframe d (by simp [usesOr, hd]))
  | some u =>
    simp only [ha] at h
    cases hb : B.spec u.2 with
    | none =>
      have hA := A.run u.1 bs u.2 o cs ha
        (fun d hd => hframe d (by simp [usesOr, hd]))
      rw [hAB] at hA
      obtain ⟨j, bs', o', cs', hj, hrun⟩ := B.rej u.2 ((A.enc u.1).reverse ++ o) cs hb
        (fun d hd => hframe d (by simp [usesOr, hd]))
      refine ⟨A.cost u.1 + j, bs', o', cs', ?_, RunsTo.trans hA hrun⟩
      have hlen : bs.length = (A.enc u.1).length + u.2.length := by
        rw [A.sound u.1 bs u.2 ha, List.length_append]
      have hc := A.cost_le u.1
      omega
    | some v => simp [hb] at h

end Prod

/-! ## The tagged branch -/

section Tag

variable {Λ : Type} {M : Λ → TM2.Stmt alph Λ St} {α β : Type} {T1 T2 : Λ}

theorem tag_sound (A : Compiled Λ M α) (B : Compiled Λ M β) :
    ∀ (x : α ⊕ β) (bs rest : List Bool), tagSpec A.spec B.spec bs = some (x, rest) →
      bs = encTag A.enc B.enc x ++ rest := by
  intro x bs rest h
  match bs with
  | [] => simp [tagSpec] at h
  | [b] => cases b <;> simp [tagSpec] at h
  | false :: b :: bs₁ => simp [tagSpec] at h
  | true :: false :: bs₁ =>
    simp only [tagSpec] at h
    cases ha : A.spec bs₁ with
    | none => simp [ha] at h
    | some u =>
      simp only [ha, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1, ← h.2]
      simp only [encTag, List.cons_append, List.nil_append]
      rw [A.sound u.1 bs₁ u.2 ha]
  | true :: true :: bs₁ =>
    simp only [tagSpec] at h
    cases hb : B.spec bs₁ with
    | none => simp [hb] at h
    | some u =>
      simp only [hb, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1, ← h.2]
      simp only [encTag, List.cons_append, List.nil_append]
      rw [B.sound u.1 bs₁ u.2 hb]

theorem tag_cost_le (A : Compiled Λ M α) (B : Compiled Λ M β) :
    ∀ x : α ⊕ β, costTag A.cost B.cost x ≤ 2 * (encTag A.enc B.enc x).length := by
  intro x
  cases x with
  | inl a =>
    simp only [costTag, encTag, List.length_append, List.length_cons]
    have h := A.cost_le a
    omega
  | inr b =>
    simp only [costTag, encTag, List.length_append, List.length_cons]
    have h := B.cost_le b
    omega

/-- **The tagged branch's run**: the tag pair costs two transitions and dispatches to the
branch the tag names; both branches leave the machine at the same exit. -/
theorem tag_run (A : Compiled Λ M α) (B : Compiled Λ M β) (hAB : A.exit = B.exit)
    (h1 : M T1 = pairFirst T2) (h2 : M T2 = tagSecond A.entry B.entry) :
    ∀ (x : α ⊕ β) (bs rest : List Bool) (o : List Bool) (cs : Ctr → List Unit),
      tagSpec A.spec B.spec bs = some (x, rest) →
      (∀ d, usesOr A.uses B.uses d = true → cs d = []) →
        RunsTo M (costTag A.cost B.cost x) (cfg .start T1 bs o cs)
          (cfg .start A.exit rest ((encTag A.enc B.enc x).reverse ++ o) cs) := by
  intro x bs rest o cs h hframe
  match bs with
  | [] => simp [tagSpec] at h
  | [b] => cases b <;> simp [tagSpec] at h
  | false :: b :: bs₁ => simp [tagSpec] at h
  | true :: false :: bs₁ =>
    simp only [tagSpec] at h
    cases ha : A.spec bs₁ with
    | none => simp [ha] at h
    | some u =>
      simp only [ha, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1, ← h.2]
      simp only [encTag, costTag, List.cons_append, List.nil_append, List.reverse_cons]
      have hstep : RunsTo M (1 + 1)
          (cfg .start T1 (true :: false :: bs₁) o cs)
          (cfg .start A.entry bs₁ (false :: true :: o) cs) :=
        RunsTo.trans (RunsTo.one (step_pairFirst_cons T1 T2 h1 .start true (false :: bs₁) o cs))
          (RunsTo.one (step_tagSecond_left T2 A.entry B.entry h2 bs₁ (true :: o) cs))
      have hA := A.run u.1 bs₁ u.2 (false :: true :: o) cs ha
        (fun d hd => hframe d (by simp [usesOr, hd]))
      have h3 := RunsTo.trans hstep hA
      have hc : 1 + 1 + A.cost u.1 = 2 + A.cost u.1 := by omega
      rw [hc] at h3
      simpa using h3
  | true :: true :: bs₁ =>
    simp only [tagSpec] at h
    cases hb : B.spec bs₁ with
    | none => simp [hb] at h
    | some u =>
      simp only [hb, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1, ← h.2]
      simp only [encTag, costTag, List.cons_append, List.nil_append, List.reverse_cons]
      have hstep : RunsTo M (1 + 1)
          (cfg .start T1 (true :: true :: bs₁) o cs)
          (cfg .start B.entry bs₁ (true :: true :: o) cs) :=
        RunsTo.trans (RunsTo.one (step_pairFirst_cons T1 T2 h1 .start true (true :: bs₁) o cs))
          (RunsTo.one (step_tagSecond_right T2 A.entry B.entry h2 bs₁ (true :: o) cs))
      have hB := B.run u.1 bs₁ u.2 (true :: true :: o) cs hb
        (fun d hd => hframe d (by simp [usesOr, hd]))
      have h3 := RunsTo.trans hstep hB
      have hc : 1 + 1 + B.cost u.1 = 2 + B.cost u.1 := by omega
      rw [hc, ← hAB] at h3
      simpa using h3

/-- **The tagged branch's rejection**: a missing or malformed tag pair, or a failing
branch. -/
theorem tag_rej (A : Compiled Λ M α) (B : Compiled Λ M β) (_hAB : A.exit = B.exit)
    (h1 : M T1 = pairFirst T2) (h2 : M T2 = tagSecond A.entry B.entry) :
    ∀ (bs : List Bool) (o : List Bool) (cs : Ctr → List Unit),
      tagSpec A.spec B.spec bs = none →
      (∀ d, usesOr A.uses B.uses d = true → cs d = []) →
        ∃ (j : Nat) (bs' : List Bool) (o' : List Bool) (cs' : Ctr → List Unit),
          j ≤ 2 * bs.length + 2 ∧
            RunsTo M j (cfg .start T1 bs o cs) (hlt .reject bs' o' cs') := by
  intro bs o cs h hframe
  match bs with
  | [] => exact ⟨1, _, _, _, by simp, RunsTo.one (step_pairFirst_nil T1 T2 h1 .start o cs)⟩
  | [b] =>
    exact ⟨1 + 1, _, _, _, by simp, RunsTo.trans
      (RunsTo.one (step_pairFirst_cons T1 T2 h1 .start b [] o cs))
      (RunsTo.one (step_tagSecond_nil T2 A.entry B.entry h2 b (b :: o) cs))⟩
  | false :: b :: bs₁ =>
    exact ⟨1 + 1, _, _, _, by simp, RunsTo.trans
      (RunsTo.one (step_pairFirst_cons T1 T2 h1 .start false (b :: bs₁) o cs))
      (RunsTo.one (step_tagSecond_bad T2 A.entry B.entry h2 b bs₁ (false :: o) cs))⟩
  | true :: false :: bs₁ =>
    simp only [tagSpec] at h
    have ha : A.spec bs₁ = none := by
      cases ha : A.spec bs₁ with
      | none => rfl
      | some u => rw [ha] at h; exact absurd h (by simp)
    have hstep : RunsTo M (1 + 1)
        (cfg .start T1 (true :: false :: bs₁) o cs)
        (cfg .start A.entry bs₁ (false :: true :: o) cs) :=
      RunsTo.trans (RunsTo.one (step_pairFirst_cons T1 T2 h1 .start true (false :: bs₁) o cs))
        (RunsTo.one (step_tagSecond_left T2 A.entry B.entry h2 bs₁ (true :: o) cs))
    obtain ⟨j, bs', o', cs', hj, hrun⟩ := A.rej bs₁ (false :: true :: o) cs ha
      (fun d hd => hframe d (by simp [usesOr, hd]))
    refine ⟨1 + 1 + j, bs', o', cs', ?_, RunsTo.trans hstep hrun⟩
    simp only [List.length_cons]
    omega
  | true :: true :: bs₁ =>
    simp only [tagSpec] at h
    have hb : B.spec bs₁ = none := by
      cases hb : B.spec bs₁ with
      | none => rfl
      | some u => rw [hb] at h; exact absurd h (by simp)
    have hstep : RunsTo M (1 + 1)
        (cfg .start T1 (true :: true :: bs₁) o cs)
        (cfg .start B.entry bs₁ (true :: true :: o) cs) :=
      RunsTo.trans (RunsTo.one (step_pairFirst_cons T1 T2 h1 .start true (true :: bs₁) o cs))
        (RunsTo.one (step_tagSecond_right T2 A.entry B.entry h2 bs₁ (true :: o) cs))
    obtain ⟨j, bs', o', cs', hj, hrun⟩ := B.rej bs₁ (true :: true :: o) cs hb
      (fun d hd => hframe d (by simp [usesOr, hd]))
    refine ⟨1 + 1 + j, bs', o', cs', ?_, RunsTo.trans hstep hrun⟩
    simp only [List.length_cons]
    omega

end Tag

/-! ## The counted list, over an arbitrary compiled element

The centrepiece: the element is any `Compiled` field whose exit returns to the loop, and the
list's own counter must be one the element does not touch — the distinctness that replaces a
dynamic counter-frame invariant. -/

section ListC

variable {Λ : Type} {M : Λ → TM2.Stmt alph Λ St} {α : Type} {d : Ctr} {l1 l2 lp cont : Λ}

theorem list_sound (E : Compiled Λ M α) :
    ∀ (as : List α) (bs rest : List Bool), decListB E.spec bs = some (as, rest) →
      bs = encListB E.enc as ++ rest := by
  intro as bs rest h
  rw [decListB] at h
  cases hn : Stage.decNatBits bs with
  | none => simp [hn] at h
  | some u =>
    simp only [hn] at h
    have hlen : as.length = u.1 := decCountB_length E.spec u.1 u.2 as rest h
    have hbs : bs = encNum u.1 ++ u.2 := specNum_sound bs u.1 u.2 hn
    have hu : u.2 = as.flatMap E.enc ++ rest :=
      decCountB_sound E.spec E.enc (fun a bs' rest' hh => E.sound a bs' rest' hh) u.1 u.2 as
        rest h
    rw [encListB, hlen, hbs, hu, List.append_assoc]

theorem list_cost_le (E : Compiled Λ M α) :
    ∀ as : List α, costListB E.cost as ≤ 2 * (encListB E.enc as).length := by
  intro as
  simp only [costListB, encListB, List.length_append, length_encNum]
  have h := elemsCost_le E.cost E.enc (fun a => E.cost_le a) as
  omega

/-- **The loop, run to its continuation**: one counter tick consumed per element, each element
run by its own compiled field, the consumed bits reversed on the output stack, the counters
restored. -/
theorem list_loop_run (E : Compiled Λ M α) (hp : M lp = loopCtr d E.entry cont)
    (hE : E.exit = lp) (hd : E.uses d = false) :
    ∀ (n : Nat) (as : List α) (bs rest : List Bool) (o : List Bool) (cs : Ctr → List Unit),
      decCountB E.spec n bs = some (as, rest) →
      (∀ x, E.uses x = true → cs x = []) → cs d = [] →
        RunsTo M (elemsCost E.cost as)
          (cfg .start lp bs o (Function.update cs d (List.replicate n ())))
          (cfg .start lp rest ((as.flatMap E.enc).reverse ++ o) cs) := by
  intro n
  induction n with
  | zero =>
    intro as bs rest o cs h _ hd0
    rw [decCountB] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hcs : Function.update cs d (List.replicate 0 ()) = cs := ctr_eq_self cs d hd0
    rw [hcs]
    simpa [elemsCost] using RunsTo.refl M (cfg .start lp bs o cs)
  | succ n ih =>
    intro as bs rest o cs h hframe hd0
    rw [decCountB] at h
    cases hE1 : E.spec bs with
    | none => simp [hE1] at h
    | some u =>
      simp only [hE1] at h
      cases hc : decCountB E.spec n u.2 with
      | none => simp [hc] at h
      | some q =>
        simp only [hc, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hrep : Function.update cs d (List.replicate (n + 1) ())
            = Function.update cs d (() :: List.replicate n ()) := by
          rw [List.replicate_succ]
        have hstep : RunsTo M 1
            (cfg .start lp bs o (Function.update cs d (List.replicate (n + 1) ())))
            (cfg .start E.entry bs o (Function.update cs d (List.replicate n ()))) := by
          rw [hrep]
          have h' := step_loopCtr_cons lp E.entry cont d hp .start bs o
            (Function.update cs d (() :: List.replicate n ())) (List.replicate n ())
            (ctr_self cs d _)
          rw [ctr_idem] at h'
          exact RunsTo.one h'
        have hframe' : ∀ x, E.uses x = true →
            Function.update cs d (List.replicate n ()) x = [] := by
          intro x hx
          have hxd : x ≠ d := by
            intro hxd
            rw [hxd, hd] at hx
            exact absurd hx (by simp)
          rw [Function.update_of_ne hxd]
          exact hframe x hx
        have hrun := E.run u.1 bs u.2 o
          (Function.update cs d (List.replicate n ())) hE1 hframe'
        rw [hE] at hrun
        have hih := ih q.1 u.2 q.2 ((E.enc u.1).reverse ++ o) cs hc hframe hd0
        have h3 := RunsTo.trans (RunsTo.trans hstep hrun) hih
        have hcost : 1 + E.cost u.1 + elemsCost E.cost q.1
            = elemsCost E.cost (u.1 :: q.1) := by
          rw [elemsCost]
          omega
        rw [hcost] at h3
        simpa [List.flatMap_cons, List.reverse_append, List.append_assoc] using h3

/-- **The list's run**: the length prefix ticks the counter, the loop runs the elements, and a
final loop step returns to the continuation — exactly `costListB` transitions. -/
theorem list_run (E : Compiled Λ M α) (h1 : M l1 = pairFirst l2)
    (h2 : M l2 = numSecondCtr d l1 lp) (hp : M lp = loopCtr d E.entry cont)
    (hE : E.exit = lp) (hd : E.uses d = false) :
    ∀ (as : List α) (bs rest : List Bool) (o : List Bool) (cs : Ctr → List Unit),
      decListB E.spec bs = some (as, rest) →
      (∀ x, usesAdd d E.uses x = true → cs x = []) →
        RunsTo M (costListB E.cost as) (cfg .start l1 bs o cs)
          (cfg .start cont rest ((encListB E.enc as).reverse ++ o) cs) := by
  intro as bs rest o cs h hframe
  have hd0 : cs d = [] := hframe d (by simp [usesAdd])
  have hframeE : ∀ x, E.uses x = true → cs x = [] :=
    fun x hx => hframe x (by simp [usesAdd, hx])
  rw [decListB] at h
  cases hn : Stage.decNatBits bs with
  | none => simp [hn] at h
  | some u =>
    simp only [hn] at h
    have hlen : as.length = u.1 := decCountB_length E.spec u.1 u.2 as rest h
    have hbs : bs = encNum u.1 ++ u.2 := specNum_sound bs u.1 u.2 hn
    have hpre : RunsTo M (2 * u.1 + 2) (cfg .start l1 bs o cs)
        (cfg .start lp u.2 ((encNum u.1).reverse ++ o)
          (Function.update cs d (List.replicate u.1 ()))) := by
      rw [hbs]
      have h' := numCtr_run (d := d) h1 h2 u.1 u.2 o cs
      rw [hd0, List.append_nil] at h'
      exact h'
    have hloop : RunsTo M (elemsCost E.cost as)
        (cfg .start lp u.2 ((encNum u.1).reverse ++ o)
          (Function.update cs d (List.replicate u.1 ())))
        (cfg .start lp rest ((as.flatMap E.enc).reverse ++ ((encNum u.1).reverse ++ o))
          cs) :=
      list_loop_run E hp hE hd u.1 as u.2 rest _ cs h hframeE hd0
    have hfin : RunsTo M 1
        (cfg .start lp rest ((as.flatMap E.enc).reverse ++ ((encNum u.1).reverse ++ o)) cs)
        (cfg .start cont rest ((as.flatMap E.enc).reverse ++ ((encNum u.1).reverse ++ o))
          cs) :=
      RunsTo.one (step_loopCtr_nil lp E.entry cont d hp .start rest _ cs hd0)
    have h3 := RunsTo.trans (RunsTo.trans hpre hloop) hfin
    have hcost : 2 * u.1 + 2 + elemsCost E.cost as + 1 = costListB E.cost as := by
      rw [costListB, hlen]
    rw [hcost] at h3
    have hout : (encListB E.enc as).reverse ++ o
        = (as.flatMap E.enc).reverse ++ ((encNum u.1).reverse ++ o) := by
      rw [encListB, hlen, List.reverse_append, List.append_assoc]
    rw [hout]
    exact h3

/-- **Rejection inside the loop**: the well-formed elements run to the continuation and the
failing one rejects, within a bound linear in the bits and the remaining count. -/
theorem list_loop_fail (E : Compiled Λ M α) (hp : M lp = loopCtr d E.entry cont)
    (hE : E.exit = lp) (hd : E.uses d = false) :
    ∀ (n : Nat) (bs : List Bool) (o : List Bool) (cs : Ctr → List Unit),
      decCountB E.spec n bs = none →
      (∀ x, E.uses x = true → cs x = []) → cs d = [] →
        ∃ (j : Nat) (bs' : List Bool) (o' : List Bool) (cs' : Ctr → List Unit),
          j ≤ 2 * bs.length + 2 + n ∧
            RunsTo M j (cfg .start lp bs o (Function.update cs d (List.replicate n ())))
              (hlt .reject bs' o' cs') := by
  intro n
  induction n with
  | zero =>
    intro bs o cs h
    rw [decCountB] at h
    exact absurd h (by simp)
  | succ n ih =>
    intro bs o cs h hframe hd0
    rw [decCountB] at h
    have hrep : Function.update cs d (List.replicate (n + 1) ())
        = Function.update cs d (() :: List.replicate n ()) := by
      rw [List.replicate_succ]
    have hstep : RunsTo M 1
        (cfg .start lp bs o (Function.update cs d (List.replicate (n + 1) ())))
        (cfg .start E.entry bs o (Function.update cs d (List.replicate n ()))) := by
      rw [hrep]
      have h' := step_loopCtr_cons lp E.entry cont d hp .start bs o
        (Function.update cs d (() :: List.replicate n ())) (List.replicate n ())
        (ctr_self cs d _)
      rw [ctr_idem] at h'
      exact RunsTo.one h'
    have hframe' : ∀ x, E.uses x = true →
        Function.update cs d (List.replicate n ()) x = [] := by
      intro x hx
      have hxd : x ≠ d := by
        intro hxd
        rw [hxd, hd] at hx
        exact absurd hx (by simp)
      rw [Function.update_of_ne hxd]
      exact hframe x hx
    cases hE1 : E.spec bs with
    | none =>
      obtain ⟨j, bs', o', cs', hj, hrun⟩ :=
        E.rej bs o (Function.update cs d (List.replicate n ())) hE1 hframe'
      exact ⟨1 + j, bs', o', cs', by omega, RunsTo.trans hstep hrun⟩
    | some u =>
      simp only [hE1] at h
      have hc : decCountB E.spec n u.2 = none := by
        cases hc : decCountB E.spec n u.2 with
        | none => rfl
        | some q => simp only [hc] at h; exact absurd h (by simp)
      have hrun := E.run u.1 bs u.2 o (Function.update cs d (List.replicate n ())) hE1 hframe'
      rw [hE] at hrun
      obtain ⟨j, bs', o', cs', hj, hrej⟩ :=
        ih u.2 ((E.enc u.1).reverse ++ o) cs hc hframe hd0
      refine ⟨1 + E.cost u.1 + j, bs', o', cs', ?_,
        RunsTo.trans (RunsTo.trans hstep hrun) hrej⟩
      have hlen : bs.length = (E.enc u.1).length + u.2.length := by
        rw [E.sound u.1 bs u.2 hE1, List.length_append]
      have hcost := E.cost_le u.1
      omega

/-- **The list's rejection**: a malformed length prefix, or a failure inside the loop. -/
theorem list_rej (E : Compiled Λ M α) (h1 : M l1 = pairFirst l2)
    (h2 : M l2 = numSecondCtr d l1 lp) (hp : M lp = loopCtr d E.entry cont)
    (hE : E.exit = lp) (hd : E.uses d = false) :
    ∀ (bs : List Bool) (o : List Bool) (cs : Ctr → List Unit),
      decListB E.spec bs = none →
      (∀ x, usesAdd d E.uses x = true → cs x = []) →
        ∃ (j : Nat) (bs' : List Bool) (o' : List Bool) (cs' : Ctr → List Unit),
          j ≤ 2 * bs.length + 2 ∧
            RunsTo M j (cfg .start l1 bs o cs) (hlt .reject bs' o' cs') := by
  intro bs o cs h hframe
  have hd0 : cs d = [] := hframe d (by simp [usesAdd])
  have hframeE : ∀ x, E.uses x = true → cs x = [] :=
    fun x hx => hframe x (by simp [usesAdd, hx])
  rw [decListB] at h
  cases hn : Stage.decNatBits bs with
  | none =>
    obtain ⟨j, bs', o', cs', hj, hrun⟩ := numCtr_fail (d := d) h1 h2 bs.length bs le_rfl hn o cs
    exact ⟨j, bs', o', cs', by omega, hrun⟩
  | some u =>
    simp only [hn] at h
    have hbs : bs = encNum u.1 ++ u.2 := specNum_sound bs u.1 u.2 hn
    have hlen : bs.length = 2 * u.1 + 2 + u.2.length := by
      rw [hbs, List.length_append, length_encNum]
    have hpre : RunsTo M (2 * u.1 + 2) (cfg .start l1 bs o cs)
        (cfg .start lp u.2 ((encNum u.1).reverse ++ o)
          (Function.update cs d (List.replicate u.1 ()))) := by
      rw [hbs]
      have h' := numCtr_run (d := d) h1 h2 u.1 u.2 o cs
      rw [hd0, List.append_nil] at h'
      exact h'
    obtain ⟨j, bs', o', cs', hj, hrej⟩ :=
      list_loop_fail E hp hE hd u.1 u.2 ((encNum u.1).reverse ++ o) cs h hframeE hd0
    refine ⟨2 * u.1 + 2 + j, bs', o', cs', ?_, RunsTo.trans hpre hrej⟩
    omega

end ListC

end Silmaril.Proofs.Computability.Pds.Grammar
