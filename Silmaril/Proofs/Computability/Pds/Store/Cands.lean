module

public import Silmaril.Proofs.Computability.Pds.Store.Base

/-!
# Candidate-edge serialization

The target loop leaves a rule's obligation sets as **masks** on the store stack. What a saturation
round consumes is a store of **encoded edge records** — `satStep_run`'s candidate list. This
module writes the one into the other, on the same `FinTM2` and from the same frame: the rule's
source and the symbol it pops are still in the record, the declaration records are still in the
frame, and each mask says which declarations its edge's obligation list holds.

One record a mask: the source tagged as a control state, the popped symbol, the target list's own
unary count, and the selected declarations' encodings in declaration order — which is exactly
`Encode.encEdge ⟨inl source, pop, maskOf states m⟩`. Nothing is precomputed: the count is taken by
counting the selected positions as the mask is walked against the declaration records, and the
records themselves are the ones the frame carries.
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

/-! ## One mask, walked against the declaration records

The mask's bits are on the key and the declaration records on the frame: one transition a bit and
one a declaration symbol, each record copied back so the frame can be restored exactly, and the
selected ones copied out and counted. -/

theorem step_ce1_nil (w : WSt) (s : WStk → List WSym) (h : s .key = []) :
    TM2.step wProgram (wcfg .ce1 w s)
      = some (wcfg .ce3 { sym := none, eq := w.eq, hit := false } s) := by
  show some (TM2.stepAux (wProgram .ce1) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_nil, List.tail_nil]
  rw [upd_self h]
  rfl

theorem step_ce1_cons (w : WSt) (s : WStk → List WSym) (b : WSym) (bs : List WSym)
    (h : s .key = b :: bs) :
    TM2.step wProgram (wcfg .ce1 w s)
      = some (wcfg .ce2 { sym := some b, eq := w.eq, hit := b == WSym.tok Tok.s }
          (Function.update s .key bs)) := by
  show some (TM2.stepAux (wProgram .ce1) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false]
  rfl

theorem step_ce2_nil (w : WSt) (s : WStk → List WSym) (h : s .cand = []) :
    TM2.step wProgram (wcfg .ce2 w s) = some (wcfg .ce3 { w with sym := none } s) := by
  show some (TM2.stepAux (wProgram .ce2) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_nil, List.tail_nil]
  rw [upd_self h]
  rfl

/-- A record's end, with its bit set: the separator goes back on the copy and one unit of the
target count is written. -/
theorem step_ce2_sep_hit (w : WSt) (s : WStk → List WSym) (xs : List WSym)
    (h : s .cand = WSym.sep :: xs) (hh : w.hit = true) :
    TM2.step wProgram (wcfg .ce2 w s)
      = some (wcfg .ce1 { w with sym := some WSym.sep }
          (Function.update (Function.update (Function.update s .cand xs) .cbk
            (WSym.sep :: s .cbk)) .npre (WSym.tok Tok.u :: s .npre))) := by
  show some (TM2.stepAux (wProgram .ce2) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, beq_self_eq_true, Bool.cond_true, hh,
    Function.update_of_ne (by decide : WStk.cbk ≠ WStk.cand),
    Function.update_of_ne (by decide : WStk.npre ≠ WStk.cand),
    Function.update_of_ne (by decide : WStk.npre ≠ WStk.cbk)]
  rfl

/-- And with its bit clear: only the copy. -/
theorem step_ce2_sep_miss (w : WSt) (s : WStk → List WSym) (xs : List WSym)
    (h : s .cand = WSym.sep :: xs) (hh : w.hit = false) :
    TM2.step wProgram (wcfg .ce2 w s)
      = some (wcfg .ce1 { w with sym := some WSym.sep }
          (Function.update (Function.update s .cand xs) .cbk (WSym.sep :: s .cbk))) := by
  show some (TM2.stepAux (wProgram .ce2) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, beq_self_eq_true, Bool.cond_true, hh,
    Function.update_of_ne (by decide : WStk.cbk ≠ WStk.cand)]
  rfl

theorem step_ce2_tok_hit (w : WSt) (s : WStk → List WSym) (x : WSym) (xs : List WSym)
    (h : s .cand = x :: xs) (hx : x ≠ WSym.sep) (hh : w.hit = true) :
    TM2.step wProgram (wcfg .ce2 w s)
      = some (wcfg .ce2 { w with sym := some x }
          (Function.update (Function.update (Function.update s .cand xs) .cbk
            (x :: s .cbk)) .obk (x :: s .obk))) := by
  show some (TM2.stepAux (wProgram .ce2) w s) = _
  have hb : ((some x == some WSym.sep) = false) := by
    simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
    exact hx
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, hb, hh, Bool.cond_true, Option.getD_some,
    Function.update_of_ne (by decide : WStk.cbk ≠ WStk.cand),
    Function.update_of_ne (by decide : WStk.obk ≠ WStk.cand),
    Function.update_of_ne (by decide : WStk.obk ≠ WStk.cbk)]
  rfl

theorem step_ce2_tok_miss (w : WSt) (s : WStk → List WSym) (x : WSym) (xs : List WSym)
    (h : s .cand = x :: xs) (hx : x ≠ WSym.sep) (hh : w.hit = false) :
    TM2.step wProgram (wcfg .ce2 w s)
      = some (wcfg .ce2 { w with sym := some x }
          (Function.update (Function.update s .cand xs) .cbk (x :: s .cbk))) := by
  show some (TM2.stepAux (wProgram .ce2) w s) = _
  have hb : ((some x == some WSym.sep) = false) := by
    simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
    exact hx
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, hb, hh, Option.getD_some,
    Function.update_of_ne (by decide : WStk.cbk ≠ WStk.cand)]
  rfl

/-- **One declaration record, weighed and copied**, its bit set: every symbol goes back on the
copy and out to the target list, and the record's end writes one unit of the count. -/
theorem ce2_run_hit :
    ∀ (body : List WSym) (ky kb st sb cb ou ob np pb rest : List WSym) (w : WSt),
      (∀ x ∈ body, x ≠ WSym.sep) → w.hit = true →
      ∃ (w' : WSt), w'.hit = true ∧ w'.eq = w.eq ∧ RunsTo wProgram (body.length + 1)
        (wcfg .ce2 w (wska ky kb st sb (body ++ WSym.sep :: rest) cb ou ob np pb))
        (wcfg .ce1 w' (wska ky kb st sb rest (WSym.sep :: (body.reverse ++ cb)) ou
          (body.reverse ++ ob) (WSym.tok Tok.u :: np) pb)) := by
  intro body
  induction body with
  | nil =>
    intro ky kb st sb cb ou ob np pb rest w _ hh
    refine ⟨{ w with sym := some WSym.sep }, hh, rfl, ?_⟩
    have h := step_ce2_sep_hit w (wska ky kb st sb (WSym.sep :: rest) cb ou ob np pb) rest
      (wska_at_cand ..) hh
    simp only [wska_at_cbk, wska_at_npre, wska_cand, wska_cbk, wska_npre] at h
    simpa only [List.length_nil, List.nil_append, List.reverse_nil, Nat.zero_add]
      using RunsTo.one h
  | cons x body ih =>
    intro ky kb st sb cb ou ob np pb rest w hns hh
    have hx : x ≠ WSym.sep := hns x (List.mem_cons_self ..)
    have h1 := step_ce2_tok_hit w
      (wska ky kb st sb (x :: (body ++ WSym.sep :: rest)) cb ou ob np pb) x
      (body ++ WSym.sep :: rest) (wska_at_cand ..) hx hh
    simp only [wska_at_cbk, wska_at_obk, wska_cand, wska_cbk, wska_obk] at h1
    obtain ⟨w', hw', hwe, h2⟩ := ih ky kb st sb (x :: cb) ou (x :: ob) np pb rest
      { w with sym := some x } (fun y hy => hns y (List.mem_cons_of_mem x hy)) hh
    refine ⟨w', hw', hwe, ?_⟩
    have hchain := RunsTo.trans (RunsTo.one h1) h2
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.cons_append, List.nil_append,
      Nat.add_comm 1 (body.length + 1), Nat.add_assoc] using hchain

/-- And with its bit clear: the copy only, and nothing counted. -/
theorem ce2_run_miss :
    ∀ (body : List WSym) (ky kb st sb cb ou ob np pb rest : List WSym) (w : WSt),
      (∀ x ∈ body, x ≠ WSym.sep) → w.hit = false →
      ∃ (w' : WSt), w'.hit = false ∧ w'.eq = w.eq ∧ RunsTo wProgram (body.length + 1)
        (wcfg .ce2 w (wska ky kb st sb (body ++ WSym.sep :: rest) cb ou ob np pb))
        (wcfg .ce1 w' (wska ky kb st sb rest (WSym.sep :: (body.reverse ++ cb)) ou ob
          np pb)) := by
  intro body
  induction body with
  | nil =>
    intro ky kb st sb cb ou ob np pb rest w _ hh
    refine ⟨{ w with sym := some WSym.sep }, hh, rfl, ?_⟩
    have h := step_ce2_sep_miss w (wska ky kb st sb (WSym.sep :: rest) cb ou ob np pb) rest
      (wska_at_cand ..) hh
    simp only [wska_at_cbk, wska_cand, wska_cbk] at h
    simpa only [List.length_nil, List.nil_append, List.reverse_nil, Nat.zero_add]
      using RunsTo.one h
  | cons x body ih =>
    intro ky kb st sb cb ou ob np pb rest w hns hh
    have hx : x ≠ WSym.sep := hns x (List.mem_cons_self ..)
    have h1 := step_ce2_tok_miss w
      (wska ky kb st sb (x :: (body ++ WSym.sep :: rest)) cb ou ob np pb) x
      (body ++ WSym.sep :: rest) (wska_at_cand ..) hx hh
    simp only [wska_at_cbk, wska_cand, wska_cbk] at h1
    obtain ⟨w', hw', hwe, h2⟩ := ih ky kb st sb (x :: cb) ou ob np pb rest
      { w with sym := some x } (fun y hy => hns y (List.mem_cons_of_mem x hy)) hh
    refine ⟨w', hw', hwe, ?_⟩
    have hchain := RunsTo.trans (RunsTo.one h1) h2
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.cons_append, List.nil_append,
      Nat.add_comm 1 (body.length + 1), Nat.add_assoc] using hchain

theorem encState_toks_no_sep (q : Nat ⊕ Nat) :
    ∀ x ∈ (encState q).map WSym.tok, x ≠ WSym.sep := by
  intro x hx
  obtain ⟨t, _, ht⟩ := List.mem_map.1 hx
  rw [← ht]
  exact fun hc => by simp at hc

theorem stateStore_cons' (q : Nat ⊕ Nat) (qs : List (Nat ⊕ Nat)) :
    stateStore (q :: qs) = (encState q).map WSym.tok ++ WSym.sep :: stateStore qs := by
  rw [stateStore, List.map_cons, storeSyms_cons, recSyms, stateStore, List.append_assoc,
    List.singleton_append]

/-- **The mask walked against the declaration records.** One transition a bit and one a
declaration symbol: the records come back on the copy exactly as they were, the selected ones go
out in declaration order, and the count holds one unit per selected position — which is
`maskOf states bits`, the declarations the mask denotes. -/
theorem csWalk_run :
    ∀ (states : List (Nat ⊕ Nat)) (bits : List Bool)
      (kb st sb cb ou ob np pb rest : List WSym) (w : WSt),
      bits.length = states.length →
      ∃ (w' : WSt), RunsTo wProgram ((stateStore states).length + bits.length + 1)
        (wcfg .ce1 w (wska (maskSyms bits) kb st sb (stateStore states ++ rest) cb ou ob np pb))
        (wcfg .ce3 w' (wska [] kb st sb rest ((stateStore states).reverse ++ cb) ou
          ((((maskOf states bits).flatMap encState).map WSym.tok).reverse ++ ob)
          (List.replicate (maskOf states bits).length (WSym.tok Tok.u) ++ np) pb)) := by
  intro states
  induction states with
  | nil =>
    intro bits kb st sb cb ou ob np pb rest w hlen
    have hb : bits = [] := by
      simp only [List.length_nil] at hlen
      exact List.eq_nil_of_length_eq_zero hlen
    subst hb
    refine ⟨{ sym := none, eq := w.eq, hit := false }, ?_⟩
    have h := step_ce1_nil w (wska [] kb st sb rest cb ou ob np pb) (wska_at_key ..)
    simpa only [maskSyms, maskToks, List.map_nil, stateStore, List.map_nil, storeSyms,
      List.flatMap_nil, List.nil_append, List.length_nil, List.reverse_nil, maskOf,
      List.flatMap_nil, List.replicate_zero, Nat.zero_add] using RunsTo.one h
  | cons q qs ih =>
    intro bits kb st sb cb ou ob np pb rest w hlen
    obtain ⟨b, bs, rfl⟩ : ∃ b bs, bits = b :: bs := by
      cases bits with
      | nil => exact absurd hlen (by simp)
      | cons b bs => exact ⟨b, bs, rfl⟩
    have hlen' : bs.length = qs.length := by
      simp only [List.length_cons] at hlen; omega
    have h1 := step_ce1_cons w
      (wska (maskSyms (b :: bs)) kb st sb (stateStore (q :: qs) ++ rest) cb ou ob np pb)
      (bitSym b) (maskSyms bs) (by rw [wska_at_key, maskSyms_cons])
    simp only [wska_key, bitSym_beq] at h1
    rw [stateStore_cons', List.append_assoc, List.cons_append] at h1
    have hcount : (stateStore (q :: qs)).length + (b :: bs).length + 1
        = 1 + (((encState q).map WSym.tok).length + 1)
            + ((stateStore qs).length + bs.length + 1) := by
      rw [stateStore_cons', List.length_append, List.length_cons, List.length_cons]
      omega
    rw [hcount, maskOf,
      show stateStore (q :: qs) ++ rest
          = (encState q).map WSym.tok ++ WSym.sep :: (stateStore qs ++ rest) from by
        rw [stateStore_cons', List.append_assoc, List.cons_append],
      stateStore_cons']
    cases b with
    | true =>
      obtain ⟨w2, hw2, hw2e, h2⟩ := ce2_run_hit ((encState q).map WSym.tok)
        (maskSyms bs) kb st sb cb ou ob np pb (stateStore qs ++ rest)
        { sym := some (bitSym true), eq := w.eq, hit := true } (encState_toks_no_sep q) rfl
      obtain ⟨w3, h3⟩ := ih bs kb st sb
        (WSym.sep :: (((encState q).map WSym.tok).reverse ++ cb)) ou
        (((encState q).map WSym.tok).reverse ++ ob) (WSym.tok Tok.u :: np) pb rest w2 hlen'
      refine ⟨w3, ?_⟩
      have hchain := RunsTo.trans (RunsTo.trans (RunsTo.one h1) h2) h3
      simpa only [ite_true, List.flatMap_cons, List.map_append, List.reverse_append,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.length_cons,
        replicate_tok_cons, List.replicate_succ, List.append_assoc, List.cons_append,
        List.singleton_append] using hchain
    | false =>
      obtain ⟨w2, hw2, hw2e, h2⟩ := ce2_run_miss ((encState q).map WSym.tok)
        (maskSyms bs) kb st sb cb ou ob np pb (stateStore qs ++ rest)
        { sym := some (bitSym false), eq := w.eq, hit := false } (encState_toks_no_sep q) rfl
      obtain ⟨w3, h3⟩ := ih bs kb st sb
        (WSym.sep :: (((encState q).map WSym.tok).reverse ++ cb)) ou ob np pb rest w2 hlen'
      refine ⟨w3, ?_⟩
      have hchain := RunsTo.trans (RunsTo.trans (RunsTo.one h1) h2) h3
      simpa only [Bool.false_eq_true, reduceIte, List.reverse_append, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.append_assoc, List.cons_append,
        List.singleton_append] using hchain

end Silmaril.Proofs.Computability.Pds.Store

end
