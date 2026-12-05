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

/-! ## The pieces one record needs -/

theorem maskSyms_no_sep (m : List Bool) : ∀ x ∈ maskSyms m, x ≠ WSym.sep := by
  intro x hx
  rw [maskSyms, List.mem_map] at hx
  obtain ⟨t, _, ht⟩ := hx
  rw [← ht]
  exact fun hc => by simp at hc

theorem maskSyms_eq_map (m : List Bool) : maskSyms m = (maskToks m).map WSym.tok := rfl

theorem maskOf_length_le : ∀ (states : List (Nat ⊕ Nat)) (m : List Bool),
    (maskOf states m).length ≤ states.length := by
  intro states
  induction states with
  | nil => intro m; simp [maskOf]
  | cons q qs ih =>
    intro m
    cases m with
    | nil => simp [maskOf]
    | cons b bs =>
      cases b with
      | true =>
        simp only [maskOf, ite_true, List.length_cons]
        exact Nat.succ_le_succ (ih bs)
      | false =>
        simp only [maskOf, Bool.false_eq_true, reduceIte, List.length_cons]
        exact Nat.le_succ_of_le (ih bs)

theorem maskOf_flatMap_length_le : ∀ (states : List (Nat ⊕ Nat)) (m : List Bool),
    (((maskOf states m).flatMap encState).map WSym.tok).length ≤ (stateStore states).length := by
  intro states
  induction states with
  | nil => intro m; simp [maskOf, stateStore, storeSyms]
  | cons q qs ih =>
    intro m
    have hlen : (stateStore (q :: qs)).length
        = ((encState q).map WSym.tok).length + 1 + (stateStore qs).length := by
      rw [stateStore_cons', List.length_append, List.length_cons]
      omega
    cases m with
    | nil =>
      simp only [maskOf, List.flatMap_nil, List.map_nil, List.length_nil]
      omega
    | cons b bs =>
      have hih := ih bs
      cases b with
      | true =>
        simp only [maskOf, ite_true, List.flatMap_cons, List.map_append, List.length_append,
          hlen]
        have : ((encState q).map WSym.tok).length = ((encState q).map WSym.tok).length := rfl
        omega
      | false =>
        simp only [maskOf, Bool.false_eq_true, reduceIte, hlen]
        omega


/-! ## One candidate record

The mask's walk leaves the selected declarations on the output backup and one unit of the count
per selected position; what the record needs is exactly those, below the prefix the setup kept and
above the record's own separator. -/

/-- **What one record is**: the prefix, the target list's own unary count, the selected
declarations' encodings, and the separator — which is `Encode.encEdge` of the edge the round
proposes, serialized as the candidate store's records are. -/
theorem candRec_syms (source pop : Nat) (T : List (Nat ⊕ Nat)) :
    recSyms (encEdge ⟨Sum.inl source, pop, T⟩)
      = candPrefix source pop ++ (List.replicate T.length (WSym.tok Tok.u)
          ++ WSym.tok Tok.s :: ((T.flatMap encState).map WSym.tok ++ [WSym.sep])) := by
  simp only [recSyms, encEdge, encListWith, encNat, candPrefix, List.map_append,
    List.map_replicate, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
    List.nil_append]

theorem step_ce5 (w : WSt) (s : WStk → List WSym) :
    TM2.step wProgram (wcfg .ce5 w s)
      = some (wcfg .ce6 w (Function.update s .out (WSym.tok Tok.s :: s .out))) := by
  show some (TM2.stepAux (wProgram .ce5) w s) = _
  simp only [wProgram, TM2.stepAux]
  rfl

theorem step_ce7 (w : WSt) (s : WStk → List WSym) :
    TM2.step wProgram (wcfg .ce7 w s)
      = some (wcfg .ce8 w (Function.update s .out (WSym.sep :: s .out))) := by
  show some (TM2.stepAux (wProgram .ce7) w s) = _
  simp only [wProgram, TM2.stepAux]
  rfl

/-- **One mask, one record.** The mask is taken off the store and laid out in declaration order,
walked against the declaration records — which come back exactly as they were — and the record is
written to the output: the kept prefix, the count of the selected positions, those declarations in
declaration order, and the separator. The prefix is kept for the next mask. -/
theorem candRec_run (states : List (Nat ⊕ Nat)) (source pop : Nat) (m : List Bool)
    (strRest ou rest : List WSym) (w : WSt) (hlen : m.length = states.length) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ candStepBound (stateStore states).length states.length
            (candPrefix source pop).length ∧
      RunsTo wProgram j
        (wcfg .cs0 w (wska [] (candPrefix source pop) (maskSyms m ++ WSym.sep :: strRest) []
          (stateStore states ++ WSym.ssep :: rest) [] ou [] [] []))
        (wcfg .cs0 w' (wska [] (candPrefix source pop) strRest []
          (stateStore states ++ WSym.ssep :: rest) []
          ((recSyms (encEdge ⟨Sum.inl source, pop, maskOf states m⟩)).reverse ++ ou)
          [] [] [])) := by
  -- the next mask, laid out in declaration order
  obtain ⟨w0, h0⟩ := scanRecG_run (src := WStk.str) (dst := WStk.sbk) (self := WLbl.cs0)
    (cont := WLbl.cs1) (done := WLbl.csf) rfl (by decide) (maskToks m) strRest w
    (wska [] (candPrefix source pop) (maskSyms m ++ WSym.sep :: strRest) []
      (stateStore states ++ WSym.ssep :: rest) [] ou [] [] []) rfl
  simp only [wska_at_sbk, wska_str, wska_sbk, List.append_nil] at h0
  have h1 := xfer_run (src := WStk.sbk) (dst := WStk.key) (self := WLbl.cs1)
    (cont := WLbl.ce1) (upd := fun w => { w with sym := none }) rfl (by decide)
    (maskSyms m).reverse w0
    (wska [] (candPrefix source pop) strRest (maskSyms m).reverse
      (stateStore states ++ WSym.ssep :: rest) [] ou [] [] []) rfl
  simp only [wska_at_key, wska_sbk, wska_key, List.reverse_reverse, List.length_reverse,
    List.append_nil] at h1
  -- the declarations weighed against it
  obtain ⟨w2, h2⟩ := csWalk_run states m (candPrefix source pop) strRest []
    [] ou [] [] [] (WSym.ssep :: rest) { sym := none, eq := w0.eq, hit := w0.hit }
    (by rw [hlen])
  simp only [List.append_nil] at h2
  -- and the record written
  have h3 := xfer2_run (src := WStk.kbk) (d1 := WStk.out) (d2 := WStk.pbk) (self := WLbl.ce3)
    (cont := WLbl.ce4) (upd := fun w => { w with sym := none }) rfl (by decide) (by decide)
    (by decide) (candPrefix source pop) w2
    (wska [] (candPrefix source pop) strRest [] (WSym.ssep :: rest)
      (stateStore states).reverse ou
      (((maskOf states m).flatMap encState).map WSym.tok).reverse
      (List.replicate (maskOf states m).length (WSym.tok Tok.u)) []) rfl
  simp only [wska_at_out, wska_at_pbk, wska_kbk, wska_out, wska_pbk, List.append_nil] at h3
  have h4 := xfer_run (src := WStk.npre) (dst := WStk.out) (self := WLbl.ce4)
    (cont := WLbl.ce5) (upd := fun w => { w with sym := none }) rfl (by decide)
    (List.replicate (maskOf states m).length (WSym.tok Tok.u))
    { sym := none, eq := w2.eq, hit := w2.hit }
    (wska [] [] strRest [] (WSym.ssep :: rest) (stateStore states).reverse
      ((candPrefix source pop).reverse ++ ou)
      (((maskOf states m).flatMap encState).map WSym.tok).reverse
      (List.replicate (maskOf states m).length (WSym.tok Tok.u))
      (candPrefix source pop).reverse) rfl
  simp only [wska_at_out, wska_npre, wska_out, List.length_replicate,
    List.reverse_replicate] at h4
  have h5 := step_ce5 { sym := none, eq := w2.eq, hit := w2.hit }
    (wska [] [] strRest [] (WSym.ssep :: rest) (stateStore states).reverse
      (List.replicate (maskOf states m).length (WSym.tok Tok.u)
        ++ ((candPrefix source pop).reverse ++ ou))
      (((maskOf states m).flatMap encState).map WSym.tok).reverse []
      (candPrefix source pop).reverse)
  simp only [wska_at_out, wska_out] at h5
  have h6 := xfer_run (src := WStk.obk) (dst := WStk.npre) (self := WLbl.ce6)
    (cont := WLbl.ce6b) (upd := fun w => { w with sym := none }) rfl (by decide)
    (((maskOf states m).flatMap encState).map WSym.tok).reverse
    { sym := none, eq := w2.eq, hit := w2.hit }
    (wska [] [] strRest [] (WSym.ssep :: rest) (stateStore states).reverse
      (WSym.tok Tok.s :: (List.replicate (maskOf states m).length (WSym.tok Tok.u)
        ++ ((candPrefix source pop).reverse ++ ou)))
      (((maskOf states m).flatMap encState).map WSym.tok).reverse []
      (candPrefix source pop).reverse) rfl
  simp only [wska_at_npre, wska_obk, wska_npre, List.reverse_reverse, List.length_reverse,
    List.append_nil] at h6
  have h6b := xfer_run (src := WStk.npre) (dst := WStk.out) (self := WLbl.ce6b)
    (cont := WLbl.ce7) (upd := fun w => { w with sym := none }) rfl (by decide)
    (((maskOf states m).flatMap encState).map WSym.tok)
    { sym := none, eq := w2.eq, hit := w2.hit }
    (wska [] [] strRest [] (WSym.ssep :: rest) (stateStore states).reverse
      (WSym.tok Tok.s :: (List.replicate (maskOf states m).length (WSym.tok Tok.u)
        ++ ((candPrefix source pop).reverse ++ ou))) []
      (((maskOf states m).flatMap encState).map WSym.tok)
      (candPrefix source pop).reverse) rfl
  simp only [wska_at_out, wska_npre, wska_out] at h6b
  have h7 := step_ce7 { sym := none, eq := w2.eq, hit := w2.hit }
    (wska [] [] strRest [] (WSym.ssep :: rest) (stateStore states).reverse
      ((((maskOf states m).flatMap encState).map WSym.tok).reverse
        ++ WSym.tok Tok.s :: (List.replicate (maskOf states m).length (WSym.tok Tok.u)
          ++ ((candPrefix source pop).reverse ++ ou))) [] []
      (candPrefix source pop).reverse)
  simp only [wska_at_out, wska_out] at h7
  have h8 := xfer_run (src := WStk.pbk) (dst := WStk.kbk) (self := WLbl.ce8)
    (cont := WLbl.ce9) (upd := fun w => { w with sym := none }) rfl (by decide)
    (candPrefix source pop).reverse { sym := none, eq := w2.eq, hit := w2.hit }
    (wska [] [] strRest [] (WSym.ssep :: rest) (stateStore states).reverse
      (WSym.sep :: ((((maskOf states m).flatMap encState).map WSym.tok).reverse
        ++ WSym.tok Tok.s :: (List.replicate (maskOf states m).length (WSym.tok Tok.u)
          ++ ((candPrefix source pop).reverse ++ ou)))) [] []
      (candPrefix source pop).reverse) rfl
  simp only [wska_at_kbk, wska_pbk, wska_kbk, List.reverse_reverse, List.length_reverse,
    List.append_nil] at h8
  have h9 := xfer_run (src := WStk.cbk) (dst := WStk.cand) (self := WLbl.ce9)
    (cont := WLbl.cs0) (upd := fun w => { w with sym := none }) rfl (by decide)
    (stateStore states).reverse { sym := none, eq := w2.eq, hit := w2.hit }
    (wska [] (candPrefix source pop) strRest [] (WSym.ssep :: rest)
      (stateStore states).reverse
      (WSym.sep :: ((((maskOf states m).flatMap encState).map WSym.tok).reverse
        ++ WSym.tok Tok.s :: (List.replicate (maskOf states m).length (WSym.tok Tok.u)
          ++ ((candPrefix source pop).reverse ++ ou)))) [] [] []) rfl
  simp only [wska_at_cand, wska_cbk, wska_cand, List.reverse_reverse,
    List.length_reverse] at h9
  have hrec : (recSyms (encEdge ⟨Sum.inl source, pop, maskOf states m⟩)).reverse ++ ou
      = WSym.sep :: ((((maskOf states m).flatMap encState).map WSym.tok).reverse
        ++ WSym.tok Tok.s :: (List.replicate (maskOf states m).length (WSym.tok Tok.u)
          ++ ((candPrefix source pop).reverse ++ ou))) := by
    rw [candRec_syms]
    simp only [List.reverse_append, List.reverse_cons, List.reverse_replicate,
      List.reverse_nil, List.nil_append, List.append_assoc, List.cons_append]
  have c0 := RunsTo.trans h0 h1
  have c1 := RunsTo.trans c0 h2
  have c2 := RunsTo.trans c1 h3
  have c3 := RunsTo.trans c2 h4
  have c4 := RunsTo.trans c3 (RunsTo.one h5)
  have c5 := RunsTo.trans (RunsTo.trans c4 h6) h6b
  have c6 := RunsTo.trans c5 (RunsTo.one h7)
  have c7 := RunsTo.trans c6 h8
  have hchain := RunsTo.trans c7 h9
  rw [← hrec] at hchain
  refine ⟨_, _, ?_, hchain⟩
  have hml : (maskSyms m).length = states.length := by
    rw [maskSyms, List.length_map, maskToks, List.length_map, hlen]
  have hmt : (maskToks m).length = states.length := by
    rw [maskToks, List.length_map, hlen]
  have hsel : (((maskOf states m).flatMap encState).map WSym.tok).length
      ≤ (stateStore states).length := maskOf_flatMap_length_le states m
  have hcnt : (maskOf states m).length ≤ states.length := maskOf_length_le states m
  simp only [candStepBound, hml]
  omega

theorem step_cq5 (w : WSt) (s : WStk → List WSym) :
    TM2.step wProgram (wcfg .cq5 w s)
      = some (wcfg .cq6 w (Function.update s .kbk (WSym.tok Tok.l :: s .kbk))) := by
  show some (TM2.stepAux (wProgram .cq5) w s) = _
  simp only [wProgram, TM2.stepAux]
  rfl

theorem candPrefix_eq (source pop : Nat) :
    candPrefix source pop
      = WSym.tok Tok.l :: (encNat source ++ encNat pop).map WSym.tok := by
  simp only [candPrefix, encState, List.map_append, List.map_cons, List.cons_append]

/-! ## Every mask, the setup and the finish -/

theorem candEdges_cons (states : List (Nat ⊕ Nat)) (source pop : Nat) (m : List Bool)
    (ms : List (List Bool)) :
    edgeStore (candEdges states source pop (m :: ms))
      = recSyms (encEdge ⟨Sum.inl source, pop, maskOf states m⟩)
          ++ edgeStore (candEdges states source pop ms) := by
  rw [candEdges, candEdges, List.map_cons, edgeStore, edgeStore, List.map_cons, storeSyms_cons]

theorem maskStore_cons (m : List Bool) (ms : List (List Bool)) :
    storeSyms ((m :: ms).map maskToks)
      = maskSyms m ++ WSym.sep :: storeSyms (ms.map maskToks) := by
  rw [List.map_cons, storeSyms_cons, recSyms, maskSyms, List.append_assoc, List.singleton_append]

/-- **One record a mask**, in the order the masks stand in: the records pile up on the output
backup, so that one pass lays them on the store stack in that same order. -/
theorem candLoop_run (states : List (Nat ⊕ Nat)) (source pop : Nat) :
    ∀ (ms : List (List Bool)) (ou rest : List WSym) (w : WSt),
      (∀ m ∈ ms, m.length = states.length) →
      ∃ (j : Nat) (w' : WSt),
        j ≤ ms.length * candStepBound (stateStore states).length states.length
              (candPrefix source pop).length ∧
        RunsTo wProgram j
          (wcfg .cs0 w (wska [] (candPrefix source pop) (storeSyms (ms.map maskToks)) []
            (stateStore states ++ WSym.ssep :: rest) [] ou [] [] []))
          (wcfg .cs0 w' (wska [] (candPrefix source pop) [] []
            (stateStore states ++ WSym.ssep :: rest) []
            ((edgeStore (candEdges states source pop ms)).reverse ++ ou) [] [] [])) := by
  intro ms
  induction ms with
  | nil =>
    intro ou rest w _
    refine ⟨0, w, Nat.zero_le _, ?_⟩
    have hs : storeSyms ((([] : List (List Bool))).map maskToks) = [] := by
      rw [List.map_nil, storeSyms, List.flatMap_nil]
    have he : (edgeStore (candEdges states source pop [])).reverse = [] := by
      rw [candEdges, List.map_nil, edgeStore, List.map_nil, storeSyms, List.flatMap_nil,
        List.reverse_nil]
    rw [hs, he, List.nil_append]
    exact RunsTo.refl wProgram _
  | cons m ms ih =>
    intro ou rest w hms
    obtain ⟨j1, w1, hj1, h1⟩ := candRec_run states source pop m
      (storeSyms (ms.map maskToks)) ou rest w (hms m (List.mem_cons_self ..))
    obtain ⟨j2, w2, hj2, h2⟩ := ih
      ((recSyms (encEdge ⟨Sum.inl source, pop, maskOf states m⟩)).reverse ++ ou) rest w1
      (fun m' hm' => hms m' (List.mem_cons_of_mem m hm'))
    refine ⟨j1 + j2, w2, ?_, ?_⟩
    · simp only [List.length_cons, Nat.succ_mul]
      omega
    · rw [maskStore_cons, candEdges_cons, List.reverse_append, List.append_assoc]
      exact RunsTo.trans h1 h2

/-- **The setup**: the declaration records and the frozen table parked, the rule's source and the
symbol it pops taken off the head and put straight back — and kept, with the control tag above
them, as the prefix every candidate record starts with. The frame comes out exactly as it went
in. -/
theorem candSetup_run (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (source pop : Nat) (st trailer : List WSym) (w : WSt) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ candSetupBound (stateStore states).length (edgeStore A.edges).length
            (candPrefix source pop).length ∧
      RunsTo wProgram j
        (wcfg .cq0 w (wska [] [] st []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.ssep
            :: ((encNat source ++ encNat pop).map WSym.tok
              ++ (WSym.tok Tok.s :: trailer)))) [] [] [] [] []))
        (wcfg .cs0 w' (wska [] (candPrefix source pop) st []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.ssep
            :: ((encNat source ++ encNat pop).map WSym.tok
              ++ (WSym.tok Tok.s :: trailer)))) [] [] [] [] [])) := by
  have hsplit : (encNat source ++ encNat pop).map WSym.tok ++ (WSym.tok Tok.s :: trailer)
      = (encNat source).map WSym.tok
          ++ ((encNat pop).map WSym.tok ++ (WSym.tok Tok.s :: trailer)) := by
    simp only [List.map_append, List.append_assoc]
  rw [hsplit]
  obtain ⟨w0, h0⟩ := scanStore_run (src := WStk.cand) (dst := WStk.sbk) (self := WLbl.cq0)
    (cont := WLbl.cq1) rfl (by decide) (stateStore states) (storeSyms_no_ssep _)
    (edgeStore A.edges ++ WSym.ssep :: ((encNat source).map WSym.tok
      ++ ((encNat pop).map WSym.tok ++ (WSym.tok Tok.s :: trailer)))) w
    (wska [] [] st []
      (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.ssep
        :: ((encNat source).map WSym.tok
          ++ ((encNat pop).map WSym.tok ++ (WSym.tok Tok.s :: trailer)))))
      [] [] [] [] []) rfl
  simp only [wska_at_sbk, wska_cand, wska_sbk, List.append_nil] at h0
  obtain ⟨w1, h1⟩ := scanStore_run (src := WStk.cand) (dst := WStk.obk) (self := WLbl.cq1)
    (cont := WLbl.cq2) rfl (by decide) (edgeStore A.edges) (storeSyms_no_ssep _)
    ((encNat source).map WSym.tok ++ ((encNat pop).map WSym.tok
      ++ (WSym.tok Tok.s :: trailer))) w0
    (wska [] [] st (stateStore states).reverse
      (edgeStore A.edges ++ WSym.ssep :: ((encNat source).map WSym.tok
        ++ ((encNat pop).map WSym.tok ++ (WSym.tok Tok.s :: trailer)))) [] [] [] [] []) rfl
  simp only [wska_at_obk, wska_cand, wska_obk, List.append_nil] at h1
  obtain ⟨w2, h2⟩ := moveNum_run (src := WStk.cand) (dst := WStk.cbk) (self := WLbl.cq2)
    (cont := WLbl.cq3) rfl (by decide) source _ w1
    (wska [] [] st (stateStore states).reverse
      ((encNat source).map WSym.tok
        ++ ((encNat pop).map WSym.tok ++ (WSym.tok Tok.s :: trailer))) [] []
      (edgeStore A.edges).reverse [] []) rfl
  simp only [wska_at_cbk, wska_cand, wska_cbk, List.append_nil] at h2
  obtain ⟨w3, h3⟩ := moveNum_run (src := WStk.cand) (dst := WStk.cbk) (self := WLbl.cq3)
    (cont := WLbl.cq4) rfl (by decide) pop _ w2
    (wska [] [] st (stateStore states).reverse
      ((encNat pop).map WSym.tok ++ (WSym.tok Tok.s :: trailer))
      ((encNat source).map WSym.tok).reverse [] (edgeStore A.edges).reverse [] []) rfl
  simp only [wska_at_cbk, wska_cand, wska_cbk] at h3
  rw [headSyms_rev] at h3
  have h4 := xfer2_run (src := WStk.cbk) (d1 := WStk.cand) (d2 := WStk.kbk) (self := WLbl.cq4)
    (cont := WLbl.cq5) (upd := fun w => { w with sym := none }) rfl (by decide) (by decide)
    (by decide) ((encNat source ++ encNat pop).map WSym.tok).reverse w3
    (wska [] [] st (stateStore states).reverse (WSym.tok Tok.s :: trailer)
      ((encNat source ++ encNat pop).map WSym.tok).reverse [] (edgeStore A.edges).reverse
      [] []) rfl
  simp only [wska_at_cand, wska_at_kbk, wska_cbk, wska_cand, wska_kbk, List.reverse_reverse,
    List.length_reverse, List.append_nil] at h4
  have h5 := step_cq5 { sym := none, eq := w3.eq, hit := w3.hit }
    (wska [] ((encNat source ++ encNat pop).map WSym.tok) st (stateStore states).reverse
      ((encNat source ++ encNat pop).map WSym.tok ++ (WSym.tok Tok.s :: trailer)) [] []
      (edgeStore A.edges).reverse [] [])
  simp only [wska_at_kbk, wska_kbk, ← candPrefix_eq] at h5
  have h6 := step_pushc (k := WStk.cand) (x := WSym.ssep) (L := WLbl.cq6) (L' := WLbl.cq7) rfl
    { sym := none, eq := w3.eq, hit := w3.hit }
    (wska [] (candPrefix source pop) st (stateStore states).reverse
      ((encNat source ++ encNat pop).map WSym.tok ++ (WSym.tok Tok.s :: trailer)) [] []
      (edgeStore A.edges).reverse [] [])
  simp only [wska_at_cand, wska_cand] at h6
  have h7 := xfer_run (src := WStk.obk) (dst := WStk.cand) (self := WLbl.cq7)
    (cont := WLbl.cq8) (upd := fun w => { w with sym := none }) rfl (by decide)
    (edgeStore A.edges).reverse { sym := none, eq := w3.eq, hit := w3.hit }
    (wska [] (candPrefix source pop) st (stateStore states).reverse
      (WSym.ssep :: ((encNat source ++ encNat pop).map WSym.tok
        ++ (WSym.tok Tok.s :: trailer))) [] [] (edgeStore A.edges).reverse [] []) rfl
  simp only [wska_at_cand, wska_obk, wska_cand, List.reverse_reverse,
    List.length_reverse] at h7
  have h8 := step_pushc (k := WStk.cand) (x := WSym.ssep) (L := WLbl.cq8) (L' := WLbl.cq9) rfl
    { sym := none, eq := w3.eq, hit := w3.hit }
    (wska [] (candPrefix source pop) st (stateStore states).reverse
      (edgeStore A.edges ++ WSym.ssep :: ((encNat source ++ encNat pop).map WSym.tok
        ++ (WSym.tok Tok.s :: trailer))) [] [] [] [] [])
  simp only [wska_at_cand, wska_cand] at h8
  have h9 := xfer_run (src := WStk.sbk) (dst := WStk.cand) (self := WLbl.cq9)
    (cont := WLbl.cs0) (upd := fun w => { w with sym := none }) rfl (by decide)
    (stateStore states).reverse { sym := none, eq := w3.eq, hit := w3.hit }
    (wska [] (candPrefix source pop) st (stateStore states).reverse
      (WSym.ssep :: (edgeStore A.edges ++ WSym.ssep
        :: ((encNat source ++ encNat pop).map WSym.tok ++ (WSym.tok Tok.s :: trailer))))
      [] [] [] [] []) rfl
  simp only [wska_at_cand, wska_sbk, wska_cand, List.reverse_reverse,
    List.length_reverse] at h9
  have c0 := RunsTo.trans h0 h1
  have c1 := RunsTo.trans c0 h2
  have c2 := RunsTo.trans c1 h3
  have c3 := RunsTo.trans c2 h4
  have c4 := RunsTo.trans c3 (RunsTo.one h5)
  have c5 := RunsTo.trans c4 (RunsTo.one h6)
  have c6 := RunsTo.trans c5 h7
  have c7 := RunsTo.trans c6 (RunsTo.one h8)
  have hchain := RunsTo.trans c7 h9
  rw [hsplit] at hchain
  refine ⟨_, _, ?_, hchain⟩
  have hpf : (candPrefix source pop).length
      = ((encNat source ++ encNat pop).map WSym.tok).length + 1 := by
    simp only [candPrefix, encState, List.length_map, List.length_append, List.length_cons]
    omega
  have hsp : ((encNat source ++ encNat pop).map WSym.tok).length = source + pop + 2 := by
    simp only [List.length_map, List.length_append, encNat, List.length_replicate,
      List.length_singleton]
    omega
  simp only [candSetupBound, hpf, hsp]
  omega

/-- **The masks are spent**: the kept prefix dropped and the records laid on the store stack, in
the order they were written. -/
theorem candFinish_run (cands pf frame : List WSym) (w : WSt) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ candFinishBound pf.length cands.length ∧
      RunsTo wProgram j
        (wcfg .cs0 w (wska [] pf [] [] frame [] cands.reverse [] [] []))
        (whlt w' (wska [] [] cands [] frame [] [] [] [] [])) := by
  have h0 := step_scanRec_nil (src := WStk.str) (dst := WStk.sbk) (self := WLbl.cs0)
    (cont := WLbl.cs1) (done := WLbl.csf) (L := WLbl.cs0) rfl w
    (wska [] pf [] [] frame [] cands.reverse [] [] []) (wska_at_str ..)
  have h1 := drain_run (src := WStk.kbk) (self := WLbl.csf) (cont := WLbl.csf2) rfl pf
    { w with sym := none } (wska [] pf [] [] frame [] cands.reverse [] [] []) rfl
  simp only [wska_kbk] at h1
  have h2 := xfer_run (src := WStk.out) (dst := WStk.str) (self := WLbl.csf2)
    (cont := WLbl.csf3) (upd := fun w => { w with sym := none }) rfl (by decide)
    cands.reverse { sym := none, eq := w.eq, hit := w.hit }
    (wska [] [] [] [] frame [] cands.reverse [] [] []) rfl
  simp only [wska_at_str, wska_out, wska_str, List.append_nil, List.reverse_reverse,
    List.length_reverse] at h2
  have h3 := step_hlt (L := WLbl.csf3) rfl { sym := none, eq := w.eq, hit := w.hit }
    (wska [] [] cands [] frame [] [] [] [] [])
  have hchain := RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.one h0) h1) h2)
    (RunsTo.one h3)
  refine ⟨_, _, ?_, hchain⟩
  simp only [candFinishBound]
  omega

end Silmaril.Proofs.Computability.Pds.Store

end
