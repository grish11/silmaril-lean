module

public import Silmaril.Proofs.Computability.Pds.Store.Accept

/-!
# The word run, coupled to the acceptance decision

The word machinery builds a **suffix table**: one slot per declared state, holding as masks the
obligation sets that reading the initial stack word leads to. The acceptance pass decides *one*
slot. This module is the join: on the machine, from the canonical encoded initial control tag, it
selects the initial state's slot out of the serialized table and hands it to the acceptance pass.

Nothing about the slot is computed in Lean. The selection is **keyed**: the same mask writer the
edge machinery uses writes the one-state mask of the tag against the declaration records — so
`inl 1` and `inr 1` are told apart by their encodings, not by an index — and the selection scan
then walks the serialized layer, keeping the store whose bit that mask sets and dropping the
others. The surviving store's records are laid where the acceptance pass reads its entry, with the
final-state declarations on the store stack, a second copy of the declaration records on the frame
and the trailer untouched below.
-/

@[expose] public section

namespace Silmaril.Proofs.Computability.Pds.Store

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Obligation
open Silmaril.Computability.Pds.Saturation
open Silmaril.Computability.Pds.Stage
open Silmaril.Computability.Pds.Store
open Turing

/-! ## What the selection keeps

`selectStores` is the repository's own gather selection; `selSyms` is what it looks like
serialized. For a duplicate-free declaration list, the mask of a single declaration selects
exactly that declaration's slot. -/

theorem selectStores_cons_true (bs : List Bool) (ms : List (List Bool))
    (sts : List (List (List Bool))) :
    selectStores (true :: bs) (ms :: sts) = ms :: selectStores bs sts := rfl

theorem selectStores_cons_false (bs : List Bool) (ms : List (List Bool))
    (sts : List (List (List Bool))) :
    selectStores (false :: bs) (ms :: sts) = selectStores bs sts := rfl

theorem maskFor_cons_eq (q : Nat ⊕ Nat) (qs T : List (Nat ⊕ Nat)) :
    maskFor (q :: qs) T = decide (q ∈ T) :: maskFor qs T := rfl

theorem selectStores_eq_nil_of_not_mem (q0 : Nat ⊕ Nat) :
    ∀ (states : List (Nat ⊕ Nat)) (stores : List (List (List Bool))), q0 ∉ states →
      selectStores (maskFor states [q0]) stores = [] := by
  intro states
  induction states with
  | nil => intro stores _; cases stores <;> rfl
  | cons q qs ih =>
    intro stores hq
    cases stores with
    | nil => rfl
    | cons ms rest =>
      have hb : decide (q ∈ [q0]) = false := by
        simp only [List.mem_singleton, decide_eq_false_iff_not]
        exact fun h => hq (by rw [h]; exact List.mem_cons_self ..)
      rw [maskFor_cons_eq, hb, selectStores_cons_false]
      exact ih rest (fun h => hq (List.mem_cons_of_mem _ h))

/-- **The initial state's slot, selected by its own tag.** The mask of the one declaration the
query starts from selects exactly one store, and that store is the one the declaration list pairs
it with — which is the pairing `LayerDen` speaks of. -/
theorem selectStores_maskFor_single (q0 : Nat ⊕ Nat) :
    ∀ (states : List (Nat ⊕ Nat)) (stores : List (List (List Bool))),
      stores.length = states.length → states.Nodup → q0 ∈ states →
      ∃ ms, selectStores (maskFor states [q0]) stores = [ms] ∧ (q0, ms) ∈ states.zip stores := by
  intro states
  induction states with
  | nil => intro _ _ _ hq; simp at hq
  | cons q qs ih =>
    intro stores hlen hnd hq
    cases stores with
    | nil => simp at hlen
    | cons ms rest =>
      rw [List.nodup_cons] at hnd
      by_cases hqq : q = q0
      · subst hqq
        have hb : decide (q ∈ [q]) = true := by simp
        refine ⟨ms, ?_, ?_⟩
        · rw [maskFor_cons_eq, hb, selectStores_cons_true,
            selectStores_eq_nil_of_not_mem q qs rest hnd.1]
        · rw [List.zip_cons_cons]
          exact List.mem_cons_self ..
      · have hb : decide (q ∈ [q0]) = false := by
          simp only [List.mem_singleton, decide_eq_false_iff_not]
          exact hqq
        have hq' : q0 ∈ qs := by
          rcases List.mem_cons.1 hq with h | h
          · exact absurd h.symm hqq
          · exact h
        obtain ⟨ms', hsel, hzip⟩ := ih rest (by simpa using hlen) hnd.2 hq'
        refine ⟨ms', ?_, ?_⟩
        · rw [maskFor_cons_eq, hb, selectStores_cons_false, hsel]
        · rw [List.zip_cons_cons]
          exact List.mem_cons_of_mem _ hzip

theorem selSyms_nil (bits : List Bool) : selSyms bits [] = [] := by
  cases bits <;> rfl

theorem selSyms_cons_true (bs : List Bool) (ms : List (List Bool))
    (sts : List (List (List Bool))) :
    selSyms (true :: bs) (ms :: sts) = storeSyms (ms.map maskToks) ++ selSyms bs sts := by
  rw [selSyms, selectStores_cons_true, List.flatMap_cons, ← selSyms]

theorem selSyms_cons_false (bs : List Bool) (ms : List (List Bool))
    (sts : List (List (List Bool))) :
    selSyms (false :: bs) (ms :: sts) = selSyms bs sts := by
  rw [selSyms, selectStores_cons_false, ← selSyms]

/-- The selection never grows: a slot's records are part of the serialized layer. -/
theorem selSyms_length_le :
    ∀ (bits : List Bool) (stores : List (List (List Bool))),
      (selSyms bits stores).length ≤ (layerSyms stores).length := by
  intro bits
  induction bits with
  | nil => intro stores; rw [selSyms, selectStores]; simp
  | cons b bs ih =>
    intro stores
    cases stores with
    | nil => rw [selSyms_nil]; simp
    | cons ms sts =>
      rw [layerSyms_cons, List.length_append, List.length_cons]
      cases b with
      | true =>
        rw [selSyms_cons_true, List.length_append]
        have := ih sts
        omega
      | false =>
        rw [selSyms_cons_false]
        have := ih sts
        omega

/-! ## The coupling's own steps -/

/-- **The word run's finish, continued into the coupling**: the table it has just built is still
on the store stack, the declaration records are still parked, and the coupling's mark on the frame
says the query is not done. -/
theorem step_gdp_zmark (w : WSt) (s : WStk → List WSym) (xs : List WSym)
    (h : s .cand = WSym.zmark :: xs) :
    TM2.step wProgram (wcfg .gdp w s)
      = some (wcfg .kz0 { w with sym := some WSym.zmark } (Function.update s .cand xs)) := by
  show some (TM2.stepAux (wProgram .gdp) w s) = _
  have hb : ((some WSym.zmark == some WSym.rmark) = false) := by decide
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, hb, beq_self_eq_true, Bool.cond_true]
  rfl

/-- **The mask writer's return, continued into the selection.** -/
theorem step_c8_zmark (w : WSt) (s : WStk → List WSym) (xs : List WSym)
    (h : s .cand = WSym.zmark :: xs) :
    TM2.step wProgram (wcfg .c8 w s)
      = some (wcfg .kg0 { w with sym := some WSym.zmark } (Function.update s .cand xs)) := by
  show some (TM2.stepAux (wProgram .c8) w s) = _
  have hb : ((some WSym.zmark == some WSym.tmark) = false) := by decide
  have hb2 : ((some WSym.zmark == some WSym.nmark) = false) := by decide
  have hb3 : ((some WSym.zmark == some WSym.jmark) = false) := by decide
  have hb4 : ((some WSym.zmark == some WSym.amark) = false) := by decide
  have hb5 : ((some WSym.zmark == some WSym.ymark) = false) := by decide
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, hb, hb2, hb3, hb4, hb5, beq_self_eq_true, Bool.cond_true]
  rfl

/-- **The word run, finished into the coupling**: the parked declaration copy drained onto the
frame's own stack and the coupling's mark spent. -/
theorem wordFinish_couple (sms tbl prev rest : List WSym) (w : WSt) :
    ∃ (w' : WSt),
      RunsTo wProgram (sms.length + 2)
        (wcfg .g18 w (wska [] sms.reverse prev sms.reverse (WSym.zmark :: rest) [] []
          tbl.reverse [] []))
        (wcfg .kz0 w' (wska [] [] prev sms.reverse rest [] [] tbl.reverse [] [])) := by
  have h0 := drain_run (src := WStk.kbk) (self := WLbl.g18) (cont := WLbl.gdp) rfl sms.reverse w
    (wska [] sms.reverse prev sms.reverse (WSym.zmark :: rest) [] [] tbl.reverse [] []) rfl
  simp only [wska_kbk, List.length_reverse] at h0
  have hd := step_gdp_zmark { sym := none, eq := w.eq, hit := w.hit }
    (wska [] [] prev sms.reverse (WSym.zmark :: rest) [] [] tbl.reverse [] []) rest
    (wska_at_cand ..)
  rw [wska_cand] at hd
  have hcount : sms.length + 1 + 1 = sms.length + 2 := by omega
  exact ⟨_, hcount ▸ RunsTo.trans h0 (RunsTo.one hd)⟩

/-- **The coupling's setup.** The frozen edge store is dropped — the answer does not need it
again — the encoded initial control tag is taken off the frame and laid on the store stack, where
the mask writer reads its target, and the suffix table is laid back on the frame, in order, above
a second copy of the declaration records, the final-state declarations and the trailer. What is
left is exactly the mask writer's own entry, with the coupling's mark for its return. -/
theorem couplePre_run (states q0s finals tbl trailer : List WSym) (lay : List WSym) (w : WSt)
    (hq0s : ∀ x ∈ q0s, x ≠ WSym.ssep) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ tbl.length + 2 * q0s.length + 3 * states.length + 2 * lay.length + 11 ∧
      RunsTo wProgram j
        (wcfg .kz0 w (wska [] [] lay states.reverse
          (q0s ++ WSym.ssep :: (finals ++ WSym.ssep :: trailer)) [] [] tbl.reverse [] []))
        (wcfg .c0 w' (wska [] [] q0s []
          (states ++ WSym.ssep :: WSym.zmark
            :: (lay ++ WSym.ssep :: (states ++ WSym.ssep
              :: (finals ++ WSym.ssep :: trailer)))) [] [] [] [] [])) := by
  have h0 := drain_run (src := WStk.obk) (self := WLbl.kz0) (cont := WLbl.kz1) rfl tbl.reverse w
    (wska [] [] lay states.reverse (q0s ++ WSym.ssep :: (finals ++ WSym.ssep :: trailer)) [] []
      tbl.reverse [] []) rfl
  simp only [wska_obk, List.length_reverse] at h0
  obtain ⟨w1, h1⟩ := scanStore_run (src := WStk.cand) (dst := WStk.npre) (self := WLbl.kz1)
    (cont := WLbl.kz2) rfl (by decide) q0s hq0s (finals ++ WSym.ssep :: trailer)
    { sym := none, eq := w.eq, hit := w.hit }
    (wska [] [] lay states.reverse (q0s ++ WSym.ssep :: (finals ++ WSym.ssep :: trailer)) [] []
      [] [] []) rfl
  simp only [wska_at_npre, wska_cand, wska_npre, List.append_nil] at h1
  have h2 := step_pushc (k := WStk.cand) (x := WSym.ssep) (L := WLbl.kz2) (L' := WLbl.kz3) rfl w1
    (wska [] [] lay states.reverse (finals ++ WSym.ssep :: trailer) [] [] [] q0s.reverse [])
  simp only [wska_at_cand, wska_cand] at h2
  have h3 := xfer2_run (src := WStk.sbk) (d1 := WStk.cand) (d2 := WStk.kbk) (self := WLbl.kz3)
    (cont := WLbl.kz4) (upd := fun w => { w with sym := none }) rfl (by decide) (by decide)
    (by decide) states.reverse w1
    (wska [] [] lay states.reverse (WSym.ssep :: (finals ++ WSym.ssep :: trailer)) [] [] []
      q0s.reverse []) rfl
  simp only [wska_at_cand, wska_at_kbk, wska_sbk, wska_cand, wska_kbk,
    List.reverse_reverse, List.length_reverse, List.append_nil] at h3
  have h4 := step_pushc (k := WStk.cand) (x := WSym.ssep) (L := WLbl.kz4) (L' := WLbl.kz5) rfl
    { sym := none, eq := w1.eq, hit := w1.hit }
    (wska [] states lay [] (states ++ WSym.ssep :: (finals ++ WSym.ssep :: trailer)) [] [] []
      q0s.reverse [])
  simp only [wska_at_cand, wska_cand] at h4
  have h5 := xfer_run (src := WStk.str) (dst := WStk.pbk) (self := WLbl.kz5) (cont := WLbl.kz6)
    (upd := fun w => { w with sym := none }) rfl (by decide) lay
    { sym := none, eq := w1.eq, hit := w1.hit }
    (wska [] states lay [] (WSym.ssep :: (states ++ WSym.ssep :: (finals ++ WSym.ssep :: trailer)))
      [] [] [] q0s.reverse []) rfl
  simp only [wska_at_pbk, wska_str, wska_pbk, List.append_nil] at h5
  have h6 := xfer_run (src := WStk.pbk) (dst := WStk.cand) (self := WLbl.kz6) (cont := WLbl.kz7)
    (upd := fun w => { w with sym := none }) rfl (by decide) lay.reverse
    { sym := none, eq := w1.eq, hit := w1.hit }
    (wska [] states [] [] (WSym.ssep :: (states ++ WSym.ssep :: (finals ++ WSym.ssep :: trailer)))
      [] [] [] q0s.reverse lay.reverse) rfl
  simp only [wska_at_cand, wska_pbk, wska_cand, List.reverse_reverse,
    List.length_reverse] at h6
  have h7 := step_push2 (k := WStk.cand) (x := WSym.zmark) (y := WSym.ssep) (L := WLbl.kz7)
    (L' := WLbl.kz8) rfl { sym := none, eq := w1.eq, hit := w1.hit }
    (wska [] states [] [] (lay ++ WSym.ssep :: (states ++ WSym.ssep
      :: (finals ++ WSym.ssep :: trailer))) [] [] [] q0s.reverse [])
  simp only [wska_at_cand, wska_cand] at h7
  have h8 := xfer_run (src := WStk.kbk) (dst := WStk.sbk) (self := WLbl.kz8) (cont := WLbl.kz9)
    (upd := fun w => { w with sym := none }) rfl (by decide) states
    { sym := none, eq := w1.eq, hit := w1.hit }
    (wska [] states [] [] (WSym.ssep :: WSym.zmark :: (lay ++ WSym.ssep :: (states ++ WSym.ssep
      :: (finals ++ WSym.ssep :: trailer)))) [] [] [] q0s.reverse []) rfl
  simp only [wska_at_sbk, wska_kbk, wska_sbk, List.append_nil] at h8
  have h9 := xfer_run (src := WStk.sbk) (dst := WStk.cand) (self := WLbl.kz9) (cont := WLbl.kz10)
    (upd := fun w => { w with sym := none }) rfl (by decide) states.reverse
    { sym := none, eq := w1.eq, hit := w1.hit }
    (wska [] [] [] states.reverse (WSym.ssep :: WSym.zmark :: (lay ++ WSym.ssep
      :: (states ++ WSym.ssep :: (finals ++ WSym.ssep :: trailer)))) [] [] [] q0s.reverse []) rfl
  simp only [wska_at_cand, wska_sbk, wska_cand, List.reverse_reverse,
    List.length_reverse] at h9
  have h10 := xfer_run (src := WStk.npre) (dst := WStk.str) (self := WLbl.kz10) (cont := WLbl.c0)
    (upd := fun w => { w with sym := none }) rfl (by decide) q0s.reverse
    { sym := none, eq := w1.eq, hit := w1.hit }
    (wska [] [] [] [] (states ++ WSym.ssep :: WSym.zmark :: (lay ++ WSym.ssep
      :: (states ++ WSym.ssep :: (finals ++ WSym.ssep :: trailer)))) [] [] [] q0s.reverse []) rfl
  simp only [wska_at_str, wska_npre, wska_str, List.reverse_reverse,
    List.length_reverse, List.append_nil] at h10
  have c1 := RunsTo.trans h0 h1
  have c2 := RunsTo.trans c1 (RunsTo.one h2)
  have c3 := RunsTo.trans c2 h3
  have c4 := RunsTo.trans c3 (RunsTo.one h4)
  have c5 := RunsTo.trans c4 h5
  have c6 := RunsTo.trans c5 h6
  have c7 := RunsTo.trans c6 (RunsTo.one h7)
  have c8 := RunsTo.trans c7 h8
  have c9 := RunsTo.trans c8 h9
  refine ⟨_, _, ?_, RunsTo.trans c9 h10⟩
  omega

/-- **The key mask, written from the encoded initial control tag** — the same mask writer the
edge machinery uses, dispatched into the selection. The tag is compared as a record, so two
declarations with the same index and different tags are told apart. -/
theorem maskZ_run (states tgt : List (Nat ⊕ Nat)) (KQ : Nat) (rest : List WSym) (w : WSt)
    (hKQ : ∀ q ∈ states, (encState q).length ≤ KQ) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ maskBound states.length (stateStore tgt).length KQ tgt.length ∧
      RunsTo wProgram j
        (wcfg .c0 w (wska [] [] (stateStore tgt) []
          (stateStore states ++ WSym.ssep :: WSym.zmark :: rest) [] [] [] [] []))
        (wcfg .kg0 w' (wska [] [] (stateStore tgt) [] rest []
          (maskSyms (maskFor states tgt) ++ [WSym.sep]) [] [] [])) := by
  obtain ⟨j1, w1, hj1, h1⟩ := bits_run tgt KQ states (WSym.zmark :: rest) [] w hKQ
  simp only [List.append_nil] at h1
  have h2 := step_pushc (k := WStk.out) (x := WSym.sep) (L := WLbl.c5) (L' := WLbl.c7) rfl w1
    (wska [] [] (stateStore tgt) [] (WSym.zmark :: rest)
      (maskSyms (maskFor states tgt)).reverse [] [] [] [])
  simp only [wska_at_out, wska_out] at h2
  obtain ⟨w3, h3⟩ := scanSeq_run_end (src := WStk.cbk) (dst := WStk.out) (self := WLbl.c7)
    (cont := WLbl.c8) rfl (by decide) (maskSyms (maskFor states tgt)).reverse
    (by
      intro x hx
      exact maskSyms_no_esep _ x (List.mem_reverse.1 hx))
    w1
    (wska [] [] (stateStore tgt) [] (WSym.zmark :: rest)
      (maskSyms (maskFor states tgt)).reverse [WSym.sep] [] [] []) rfl
  simp only [wska_at_out, wska_cbk, wska_out, List.reverse_reverse] at h3
  have h4 := step_c8_zmark { sym := none, eq := w3.eq, hit := w3.hit }
    (wska [] [] (stateStore tgt) [] (WSym.zmark :: rest) []
      (maskSyms (maskFor states tgt) ++ [WSym.sep]) [] [] []) rest (wska_at_cand ..)
  rw [wska_cand] at h4
  have c1 := RunsTo.trans h1 (RunsTo.one h2)
  have c2 := RunsTo.trans c1 h3
  refine ⟨_, _, ?_, RunsTo.trans c2 (RunsTo.one h4)⟩
  have hml : (maskSyms (maskFor states tgt)).reverse.length = states.length := by
    rw [List.length_reverse, maskSyms_eq, List.length_map, maskFor, List.length_map]
  simp only [maskBound, hml]
  omega

/-! ## The keyed selection -/

theorem step_kg4_nil (w : WSt) (s : WStk → List WSym) (h : s .key = []) :
    TM2.step wProgram (wcfg .kg4 w s) = some (wcfg .kg7 { w with sym := none } s) := by
  show some (TM2.stepAux (wProgram .kg4) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_nil, List.tail_nil, Option.isNone_none,
    Bool.cond_true]
  rw [upd_self h]
  rfl

theorem step_kg4_set (w : WSt) (s : WStk → List WSym) (xs : List WSym)
    (h : s .key = WSym.tok Tok.s :: xs) :
    TM2.step wProgram (wcfg .kg4 w s)
      = some (wcfg .kg5 { w with sym := some (WSym.tok Tok.s) }
          (Function.update s .key xs)) := by
  show some (TM2.stepAux (wProgram .kg4) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, beq_self_eq_true, Bool.cond_true]
  rfl

theorem step_kg4_clear (w : WSt) (s : WStk → List WSym) (x : WSym) (xs : List WSym)
    (h : s .key = x :: xs) (hx : x ≠ WSym.tok Tok.s) :
    TM2.step wProgram (wcfg .kg4 w s)
      = some (wcfg .kg6 { w with sym := some x } (Function.update s .key xs)) := by
  show some (TM2.stepAux (wProgram .kg4) w s) = _
  have hb : ((some x == some (WSym.tok Tok.s)) = false) := by
    simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
    exact hx
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, hb]
  rfl

theorem bitSym_eq_tok_s_iff (b : Bool) : bitSym b = WSym.tok Tok.s ↔ b = true := by
  cases b <;> simp only [bitSym, WSym.tok.injEq] <;> decide

/-- **The selection scan.** One bit of the key mask a store of the serialized layer: the store a
set bit names is kept on the output stack, in order, and the stores the clear bits name are
dropped. The scan stops when the mask runs out, which — the mask having one bit per declaration
and the layer one store per declaration — is exactly where the layer ends. -/
theorem kgSel_run :
    ∀ (bits : List Bool) (stores : List (List (List Bool))), bits.length = stores.length →
      ∀ (rest sel drp : List WSym) (w : WSt),
      ∃ (j : Nat) (w' : WSt) (drp' : List WSym),
        j ≤ coupleSelBound (layerSyms stores).length stores.length ∧
        drp'.length ≤ (layerSyms stores).length + drp.length ∧
        RunsTo wProgram j
          (wcfg .kg4 w (wska (maskSyms bits) [] [] [] (layerSyms stores ++ rest) [] sel [] []
            drp))
          (wcfg .kg7 w' (wska [] [] [] [] rest [] ((selSyms bits stores).reverse ++ sel) [] []
            drp')) := by
  intro bits
  induction bits with
  | nil =>
    intro stores hlen rest sel drp w
    cases stores with
    | nil =>
      have hk : maskSyms ([] : List Bool) = [] := rfl
      refine ⟨1, { w with sym := none }, drp, ?_, ?_, ?_⟩
      · simp only [coupleSelBound]
        omega
      · omega
      · have h := step_kg4_nil w (wska [] [] [] [] (layerSyms [] ++ rest) [] sel [] []
          drp) (by rw [wska_at_key])
        rw [selSyms, selectStores, hk]
        simpa only [layerSyms_nil, List.nil_append, List.flatMap_nil, List.reverse_nil,
          List.nil_append] using RunsTo.one h
    | cons ms sts => simp at hlen
  | cons b bs ih =>
    intro stores hlen rest sel drp w
    cases stores with
    | nil => simp at hlen
    | cons ms sts =>
      have hlen' : bs.length = sts.length := by simpa using hlen
      have hgroup : ∀ x ∈ storeSyms (ms.map maskToks), x ≠ WSym.ssep := storeSyms_no_ssep _
      cases b with
      | true =>
        have h0 := step_kg4_set w (wska (maskSyms (true :: bs)) [] [] []
          (layerSyms (ms :: sts) ++ rest) [] sel [] [] drp) (maskSyms bs)
          (by rw [wska_at_key, maskSyms_cons]; rfl)
        rw [wska_key] at h0
        obtain ⟨w1, h1⟩ := scanStore_run (src := WStk.cand) (dst := WStk.out) (self := WLbl.kg5)
          (cont := WLbl.kg4) rfl (by decide) (storeSyms (ms.map maskToks)) hgroup
          (layerSyms sts ++ rest) { sym := some (WSym.tok Tok.s), eq := w.eq, hit := w.hit }
          (wska (maskSyms bs) [] [] [] (layerSyms (ms :: sts) ++ rest) [] sel [] [] drp)
          (by rw [wska_at_cand, layerSyms_cons]; simp)
        simp only [wska_at_out, wska_cand, wska_out] at h1
        obtain ⟨j2, w2, drp', hj2, hd2, h2⟩ := ih sts hlen' rest
          ((storeSyms (ms.map maskToks)).reverse ++ sel) drp w1
        refine ⟨1 + ((storeSyms (ms.map maskToks)).length + 1) + j2, w2, drp', ?_, ?_, ?_⟩
        · simp only [coupleSelBound, layerSyms_cons, List.length_append, List.length_cons] at hj2 ⊢
          omega
        · simp only [layerSyms_cons, List.length_append, List.length_cons] at hd2 ⊢
          omega
        · have c1 := RunsTo.trans (RunsTo.one h0) h1
          have c2 := RunsTo.trans c1 h2
          rw [selSyms_cons_true, List.reverse_append, List.append_assoc]
          exact c2
      | false =>
        have h0 := step_kg4_clear w (wska (maskSyms (false :: bs)) [] [] []
          (layerSyms (ms :: sts) ++ rest) [] sel [] [] drp) (bitSym false) (maskSyms bs)
          (by rw [wska_at_key, maskSyms_cons]) (by
            rw [ne_eq, bitSym_eq_tok_s_iff]
            exact Bool.false_ne_true)
        rw [wska_key] at h0
        obtain ⟨w1, h1⟩ := scanStore_run (src := WStk.cand) (dst := WStk.pbk) (self := WLbl.kg6)
          (cont := WLbl.kg4) rfl (by decide) (storeSyms (ms.map maskToks)) hgroup
          (layerSyms sts ++ rest) { sym := some (bitSym false), eq := w.eq, hit := w.hit }
          (wska (maskSyms bs) [] [] [] (layerSyms (ms :: sts) ++ rest) [] sel [] [] drp)
          (by rw [wska_at_cand, layerSyms_cons]; simp)
        simp only [wska_at_pbk, wska_cand, wska_pbk] at h1
        obtain ⟨j2, w2, drp', hj2, hd2, h2⟩ := ih sts hlen' rest sel
          ((storeSyms (ms.map maskToks)).reverse ++ drp) w1
        refine ⟨1 + ((storeSyms (ms.map maskToks)).length + 1) + j2, w2, drp', ?_, ?_, ?_⟩
        · simp only [coupleSelBound, layerSyms_cons, List.length_append, List.length_cons] at hj2 ⊢
          omega
        · simp only [layerSyms_cons, List.length_append, List.length_cons, List.length_reverse]
            at hd2 ⊢
          omega
        · have c1 := RunsTo.trans (RunsTo.one h0) h1
          have c2 := RunsTo.trans c1 h2
          rw [selSyms_cons_false]
          exact c2

end Silmaril.Proofs.Computability.Pds.Store

end
