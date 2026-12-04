module

public import Silmaril.Proofs.Computability.Pds.Store

/-!
# From an encoded edge's obligation tail to a mask

The layer runs of this topic read **masks** over the declaration list. This module builds them
on the machine, from the data a saturation round actually holds: the declarations and an edge's
obligation tail, both in `Encode`'s token encoding, with no mask supplied.

Two passes:

* `s0`–`s2` **split the tail**. It is a unary count and then the targets' encodings, each
  self-delimiting (`l`/`r` tag, unary index, terminator `s`), so dropping the count and writing
  a separator after every `s` turns it into the store of records a lookup reads.
* `c0`–`c8` **write the mask**. One bit per declaration, in declaration order: the declaration
  goes on the key, the store machine's own append-if-absent answers whether it occurs among the
  targets, the bit is written, and an absent declaration's appended record is taken straight
  back off — so the target store is restored exactly. The lookup's exit reads a mark (`bmark`)
  and comes back here instead of entering the candidate loop.

Tagged indexes are distinct records (`encState` is injective), and duplicate declarations are
read one position at a time, so they get equal bits.
-/

@[expose] public section

namespace Silmaril.Proofs.Computability.Pds.Store

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Saturation
open Silmaril.Computability.Pds.Stage
open Silmaril.Computability.Pds.Store
open Turing

/-! ## Dropping a unary count -/

theorem step_dropNum_nil {src : WStk} {self cont L : WLbl}
    (hL : wProgram L = dropNum src self cont) (w : WSt) (s : WStk → List WSym)
    (h : s src = []) :
    TM2.step wProgram (wcfg L w s) = some (wcfg cont { w with sym := none } s) := by
  show some (TM2.stepAux (wProgram L) w s) = _
  rw [hL, dropNum]
  simp only [TM2.stepAux, h, List.head?_nil, List.tail_nil]
  rw [upd_self h]
  rfl

theorem step_dropNum_end {src : WStk} {self cont L : WLbl}
    (hL : wProgram L = dropNum src self cont) (w : WSt) (s : WStk → List WSym)
    (xs : List WSym) (h : s src = WSym.tok Tok.s :: xs) :
    TM2.step wProgram (wcfg L w s)
      = some (wcfg cont { w with sym := some (WSym.tok Tok.s) }
          (Function.update s src xs)) := by
  show some (TM2.stepAux (wProgram L) w s) = _
  rw [hL, dropNum]
  simp only [TM2.stepAux, h, List.head?_cons, List.tail_cons]
  rfl

theorem step_dropNum_other {src : WStk} {self cont L : WLbl}
    (hL : wProgram L = dropNum src self cont) (w : WSt) (s : WStk → List WSym)
    (x : WSym) (hx : x ≠ WSym.tok Tok.s) (xs : List WSym) (h : s src = x :: xs) :
    TM2.step wProgram (wcfg L w s)
      = some (wcfg self { w with sym := some x } (Function.update s src xs)) := by
  show some (TM2.stepAux (wProgram L) w s) = _
  have hb : ((some x) == some (WSym.tok Tok.s)) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
    exact hx
  rw [hL, dropNum]
  simp only [TM2.stepAux, h, List.head?_cons, List.tail_cons, hb, Option.isNone_some,
    Bool.cond_false]
  rfl

/-- **The count prefix, dropped**: one transition per digit and one for its terminator. -/
theorem dropNum_run {src : WStk} {self cont : WLbl}
    (hL : wProgram self = dropNum src self cont) :
    ∀ (n : Nat) (rest : List WSym) (w : WSt) (s : WStk → List WSym),
      s src = (encNat n).map WSym.tok ++ rest →
      ∃ (w' : WSt), RunsTo wProgram (n + 1) (wcfg self w s)
        (wcfg cont w' (Function.update s src rest)) := by
  intro n
  induction n with
  | zero =>
    intro rest w s hs
    refine ⟨{ w with sym := some (WSym.tok Tok.s) }, ?_⟩
    have h := step_dropNum_end hL w s rest (by
      rw [hs, encNat, List.replicate_zero, List.nil_append]
      rfl)
    simpa only [Nat.zero_add] using RunsTo.one h
  | succ n ih =>
    intro rest w s hs
    have hu : s src = WSym.tok Tok.u :: ((encNat n).map WSym.tok ++ rest) := by
      rw [hs, encNat, encNat, List.replicate_succ]
      rfl
    have h1 := step_dropNum_other hL w s (WSym.tok Tok.u) (by decide)
      ((encNat n).map WSym.tok ++ rest) hu
    obtain ⟨w', h2⟩ := ih rest { w with sym := some (WSym.tok Tok.u) }
      (Function.update s src ((encNat n).map WSym.tok ++ rest)) (by rw [Function.update_self])
    refine ⟨w', ?_⟩
    rw [Function.update_idem] at h2
    rw [show n + 1 + 1 = 1 + (n + 1) from by omega]
    exact RunsTo.trans (RunsTo.one h1) h2

/-! ## Splitting the targets into records -/

theorem step_s1_nil (w : WSt) (s : WStk → List WSym) (h : s .npre = []) :
    TM2.step wProgram (wcfg .s1 w s) = some (wcfg .s2 { w with sym := none } s) := by
  show some (TM2.stepAux (wProgram .s1) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_nil, List.tail_nil]
  rw [upd_self h]
  rfl

theorem step_s1_sep (w : WSt) (s : WStk → List WSym) (xs : List WSym)
    (h : s .npre = WSym.sep :: xs) :
    TM2.step wProgram (wcfg .s1 w s)
      = some (wcfg .s2 { w with sym := some WSym.sep } (Function.update s .npre xs)) := by
  show some (TM2.stepAux (wProgram .s1) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons]
  rfl

theorem step_s1_end (w : WSt) (s : WStk → List WSym) (xs : List WSym)
    (h : s .npre = WSym.tok Tok.s :: xs) :
    TM2.step wProgram (wcfg .s1 w s)
      = some (wcfg .s1 { w with sym := some (WSym.tok Tok.s) }
          (Function.update (Function.update s .npre xs) .pbk
            (WSym.sep :: WSym.tok Tok.s :: s .pbk))) := by
  show some (TM2.stepAux (wProgram .s1) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, Option.getD_some, Function.update_of_ne (by decide : WStk.pbk ≠ WStk.npre),
    Function.update_self, Function.update_idem]
  rfl

theorem step_s1_other (w : WSt) (s : WStk → List WSym) (t : Tok) (ht : t ≠ Tok.s)
    (xs : List WSym) (h : s .npre = WSym.tok t :: xs) :
    TM2.step wProgram (wcfg .s1 w s)
      = some (wcfg .s1 { w with sym := some (WSym.tok t) }
          (Function.update (Function.update s .npre xs) .pbk
            (WSym.tok t :: s .pbk))) := by
  show some (TM2.stepAux (wProgram .s1) w s) = _
  have hb : ((some (WSym.tok t)) == some WSym.sep) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
    exact fun hc => by simp at hc
  have hb2 : ((some (WSym.tok t)) == some (WSym.tok Tok.s)) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
    intro hc
    exact ht (by injection hc)
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, hb, hb2,
    Option.isNone_some, Bool.cond_false, Option.getD_some,
    Function.update_of_ne (by decide : WStk.pbk ≠ WStk.npre), Function.update_self]
  rfl

/-- **The splitting pass**: one transition per token, with a record separator written after each
terminator — and the records land on the backup reversed, so one more pass lays them down in
order. -/
theorem split_run :
    ∀ (ts : List Tok) (rest : List WSym) (w : WSt) (s : WStk → List WSym),
      s .npre = ts.map WSym.tok ++ WSym.sep :: rest →
      ∃ (w' : WSt), RunsTo wProgram (ts.length + 1) (wcfg .s1 w s)
        (wcfg .s2 w' (Function.update (Function.update s .npre rest) .pbk
          ((splitToks ts).reverse ++ s .pbk))) := by
  intro ts
  induction ts with
  | nil =>
    intro rest w s hs
    refine ⟨{ w with sym := some WSym.sep }, ?_⟩
    have h := step_s1_sep w s rest (by simpa using hs)
    have hd : Function.update (Function.update s .npre rest) .pbk
        ((splitToks []).reverse ++ s .pbk) = Function.update s .npre rest := by
      rw [splitToks, List.reverse_nil, List.nil_append,
        show s WStk.pbk = (Function.update s WStk.npre rest) WStk.pbk from
          (Function.update_of_ne (by decide) ..).symm, upd_id]
    rw [List.length_nil, Nat.zero_add, hd]
    exact RunsTo.one h
  | cons t ts ih =>
    intro rest w s hs
    by_cases ht : t = Tok.s
    · subst ht
      have h1 := step_s1_end w s (ts.map WSym.tok ++ WSym.sep :: rest) (by simpa using hs)
      obtain ⟨w', h2⟩ := ih rest { w with sym := some (WSym.tok Tok.s) }
        (Function.update (Function.update s .npre (ts.map WSym.tok ++ WSym.sep :: rest)) .pbk
          (WSym.sep :: WSym.tok Tok.s :: s .pbk))
        (by rw [Function.update_of_ne (by decide), Function.update_self])
      refine ⟨w', ?_⟩
      have hchain := RunsTo.trans (RunsTo.one h1) h2
      have hupd : Function.update (Function.update (Function.update
            (Function.update s .npre (ts.map WSym.tok ++ WSym.sep :: rest)) .pbk
            (WSym.sep :: WSym.tok Tok.s :: s .pbk)) .npre rest) .pbk
            ((splitToks ts).reverse ++ (Function.update (Function.update s .npre
              (ts.map WSym.tok ++ WSym.sep :: rest)) .pbk
              (WSym.sep :: WSym.tok Tok.s :: s .pbk)) .pbk)
          = Function.update (Function.update s .npre rest) .pbk
            ((splitToks (Tok.s :: ts)).reverse ++ s .pbk) := by
        rw [Function.update_self]
        funext k
        by_cases hk : k = WStk.pbk
        · subst hk
          simp only [Function.update_self, splitToks, ite_true, List.reverse_append,
            List.reverse_cons, List.reverse_nil, List.nil_append, List.append_assoc,
            List.cons_append, List.nil_append]
        · by_cases hk2 : k = WStk.npre
          · subst hk2
            simp only [Function.update_of_ne (by decide : WStk.npre ≠ WStk.pbk),
              Function.update_self]
          · simp only [Function.update_of_ne hk, Function.update_of_ne hk2]
      rw [hupd] at hchain
      rw [List.length_cons, show ts.length + 1 + 1 = 1 + (ts.length + 1) from by omega]
      exact hchain
    · have h1 := step_s1_other w s t ht (ts.map WSym.tok ++ WSym.sep :: rest) (by simpa using hs)
      obtain ⟨w', h2⟩ := ih rest { w with sym := some (WSym.tok t) }
        (Function.update (Function.update s .npre (ts.map WSym.tok ++ WSym.sep :: rest)) .pbk
          (WSym.tok t :: s .pbk))
        (by rw [Function.update_of_ne (by decide), Function.update_self])
      refine ⟨w', ?_⟩
      have hchain := RunsTo.trans (RunsTo.one h1) h2
      have hupd : Function.update (Function.update (Function.update
            (Function.update s .npre (ts.map WSym.tok ++ WSym.sep :: rest)) .pbk
            (WSym.tok t :: s .pbk)) .npre rest) .pbk
            ((splitToks ts).reverse ++ (Function.update (Function.update s .npre
              (ts.map WSym.tok ++ WSym.sep :: rest)) .pbk (WSym.tok t :: s .pbk)) .pbk)
          = Function.update (Function.update s .npre rest) .pbk
            ((splitToks (t :: ts)).reverse ++ s .pbk) := by
        rw [Function.update_self]
        funext k
        by_cases hk : k = WStk.pbk
        · subst hk
          simp only [Function.update_self, splitToks, ht, ite_false, List.reverse_append,
            List.reverse_cons, List.reverse_nil, List.nil_append, List.append_assoc,
            List.cons_append, List.nil_append]
        · by_cases hk2 : k = WStk.npre
          · subst hk2
            simp only [Function.update_of_ne (by decide : WStk.npre ≠ WStk.pbk),
              Function.update_self]
          · simp only [Function.update_of_ne hk, Function.update_of_ne hk2]
      rw [hupd] at hchain
      rw [List.length_cons, show ts.length + 1 + 1 = 1 + (ts.length + 1) from by omega]
      exact hchain

theorem splitToks_num (i : Nat) (ts : List Tok) :
    splitToks (encNat i ++ ts) = (encNat i).map WSym.tok ++ WSym.sep :: splitToks ts := by
  induction i with
  | zero =>
    rw [encNat, List.replicate_zero, List.nil_append, List.singleton_append, splitToks,
      ite_eq_left (rfl : Tok.s = Tok.s)]
    rfl
  | succ n ih =>
    have hu : encNat (n + 1) = Tok.u :: encNat n := by
      rw [encNat, encNat, List.replicate_succ, List.cons_append]
    rw [hu, List.cons_append, splitToks, ite_eq_right (by decide : ¬ (Tok.u = Tok.s)), ih,
      List.map_cons]
    simp only [List.nil_append, List.cons_append]

/-- Peeling one encoded state: its tokens, then the record separator the pass writes. -/
theorem splitToks_state (x : Nat ⊕ Nat) (ts : List Tok) :
    splitToks (encState x ++ ts) = (encState x).map WSym.tok ++ WSym.sep :: splitToks ts := by
  cases x with
  | inl i =>
    rw [encState, List.cons_append, splitToks, ite_eq_right (by decide : ¬ (Tok.l = Tok.s)),
      splitToks_num, List.map_cons]
    simp only [List.nil_append, List.cons_append]
  | inr j =>
    rw [encState, List.cons_append, splitToks, ite_eq_right (by decide : ¬ (Tok.r = Tok.s)),
      splitToks_num, List.map_cons]
    simp only [List.nil_append, List.cons_append]

/-- **And what the pass writes, on an encoded state list**: exactly the store of records a
lookup reads, one record per state, in order. -/
theorem splitToks_states :
    ∀ (xs : List (Nat ⊕ Nat)), splitToks (xs.flatMap encState) = stateStore xs := by
  intro xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, splitToks_state, ih, stateStore, List.map_cons, storeSyms_cons,
      recSyms, ← stateStore, List.append_assoc]
    simp only [List.singleton_append]

end Silmaril.Proofs.Computability.Pds.Store
