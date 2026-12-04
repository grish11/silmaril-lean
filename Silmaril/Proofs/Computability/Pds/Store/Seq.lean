module

public import Silmaril.Proofs.Computability.Pds.Store.Slot

/-!
# The whole one-letter mask sequence, driven over the declaration records

[The slot builder](Slot.lean) produces **one** declaration's slot of edge masks from the frozen
edge store. This module drives it over the declaration records themselves: the driver takes the
next record off the frame, builds that declaration's head at runtime from the record and a
reusable copy of the encoded letter, runs the slot builder with its own **exit mark**, files the
slot it comes back with, and goes on to the next record — emitting one slot per declaration, in
declaration order, including the empty slots of declarations with no outgoing edge.

Nothing is dispatched from Lean: the heads are not a Lean-built list, the slots are not Lean
masks, and the loop is the machine's own. The frozen table, the declaration records, the letter,
the records still to come and the sequence being built all ride in a protected frame on the
candidate stack, because the slot run frames every other stack.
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

/-! ## The driver's own dispatches -/

/-- The look that asks whether a slot is waiting to be filed: nothing on the stack the slot
run's exit marks, so this is the first declaration. -/
theorem step_popd_nil {src : WStk} {L La Lb : WLbl}
    (hL : wProgram L = TM2.Stmt.pop src (fun w v => { w with sym := v })
      (TM2.Stmt.branch (fun w => w.sym.isNone)
        (TM2.Stmt.goto fun _ => La) (TM2.Stmt.goto fun _ => Lb)))
    (w : WSt) (s : WStk → List WSym) (h : s src = []) :
    TM2.step wProgram (wcfg L w s) = some (wcfg La { w with sym := none } s) := by
  show some (TM2.stepAux (wProgram L) w s) = _
  rw [hL]
  simp only [TM2.stepAux, h, List.head?_nil, List.tail_nil]
  rw [upd_self h]
  rfl

/-- And with the mark there, the slot is filed: the mark is spent reading it. -/
theorem step_popd_cons {src : WStk} {L La Lb : WLbl}
    (hL : wProgram L = TM2.Stmt.pop src (fun w v => { w with sym := v })
      (TM2.Stmt.branch (fun w => w.sym.isNone)
        (TM2.Stmt.goto fun _ => La) (TM2.Stmt.goto fun _ => Lb)))
    (w : WSt) (s : WStk → List WSym) (x : WSym) (xs : List WSym) (h : s src = x :: xs) :
    TM2.step wProgram (wcfg L w s)
      = some (wcfg Lb { w with sym := some x } (Function.update s src xs)) := by
  show some (TM2.stepAux (wProgram L) w s) = _
  rw [hL]
  simp only [TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false]
  rfl

/-- The halt the driver's last label is. -/
theorem step_hlt {L : WLbl} (hL : wProgram L = TM2.Stmt.halt) (w : WSt)
    (s : WStk → List WSym) : TM2.step wProgram (wcfg L w s) = some (whlt w s) := by
  show some (TM2.stepAux (wProgram L) w s) = _
  rw [hL]
  simp only [TM2.stepAux]
  rfl

/-- Two marks written in one transition: a filed slot's store mark and the driver's own. -/
theorem step_push2 {k : WStk} {x y : WSym} {L L' : WLbl}
    (hL : wProgram L = TM2.Stmt.push k (fun _ => x)
      (TM2.Stmt.push k (fun _ => y) (TM2.Stmt.goto fun _ => L')))
    (w : WSt) (s : WStk → List WSym) :
    TM2.step wProgram (wcfg L w s)
      = some (wcfg L' w (Function.update s k (y :: x :: s k))) := by
  show some (TM2.stepAux (wProgram L) w s) = _
  rw [hL]
  simp only [TM2.stepAux, Function.update_self, Function.update_idem]
  rfl

/-! ## The bound a declaration's slot is charged at

The slot run's own bound is in the head it was given and the tails it matched, which differ from
declaration to declaration; the driver charges every declaration at the largest. -/

theorem slotBound_mono {W NT ST SM SS KQ WG N SL STL STL' M M' K K' : Nat}
    (hS : STL ≤ STL') (hM : M ≤ M') (hK : K ≤ K') :
    slotBound W NT ST SM SS KQ WG N SL STL M K
      ≤ slotBound W NT ST SM SS KQ WG N SL STL' M' K' := by
  have h1 : N * genStep WG K 0 ≤ N * genStep WG K' 0 :=
    Nat.mul_le_mul_left _ (by simp only [genStep]; omega)
  have h2 : M * slotStepBound W NT ST SM SS KQ ≤ M' * slotStepBound W NT ST SM SS KQ :=
    Nat.mul_le_mul_right _ hM
  have h3 : M * (W + 2) ≤ M' * (W + 2) := Nat.mul_le_mul_right _ hM
  simp only [slotBound, genBound]
  omega

/-! ## The frame dismantled, and the next head assembled

One pass per part of the frame, in order: the declaration records and the table are parked, the
next declaration record is taken, the records still to come are parked, and the letter is
duplicated — one copy to build this head with, one to put back. -/

theorem seqTake_run (sms tbl iter letter acc sl om : List WSym) (q : List Tok)
    (hsm : ∀ x ∈ sms, x ≠ WSym.ssep) (htb : ∀ x ∈ tbl, x ≠ WSym.esep)
    (hit : ∀ x ∈ iter, x ≠ WSym.ssep) (hlt : ∀ x ∈ letter, x ≠ WSym.ssep)
    (w : WSt) :
    ∃ (w' : WSt),
      RunsTo wProgram (sms.length + tbl.length + q.length + iter.length + letter.length + 5)
        (wcfg .p0 w (wska [] [] sl []
          (sms ++ WSym.ssep :: (tbl ++ WSym.esep :: (q.map WSym.tok ++ WSym.sep :: iter
            ++ WSym.ssep :: (letter ++ WSym.ssep :: acc)))) [] om [] [] []))
        (wcfg .p5 w' (wska [] tbl.reverse sl sms.reverse acc letter.reverse om
          (letter.reverse ++ (q.map WSym.tok).reverse) [] iter.reverse)) := by
  obtain ⟨w1, h1⟩ := scanStore_run (src := WStk.cand) (dst := WStk.sbk) (self := WLbl.p0)
    (cont := WLbl.p1) rfl (by decide) sms hsm
    (tbl ++ WSym.esep :: (q.map WSym.tok ++ WSym.sep :: iter
      ++ WSym.ssep :: (letter ++ WSym.ssep :: acc))) w
    (wska [] [] sl []
      (sms ++ WSym.ssep :: (tbl ++ WSym.esep :: (q.map WSym.tok ++ WSym.sep :: iter
        ++ WSym.ssep :: (letter ++ WSym.ssep :: acc)))) [] om [] [] []) rfl
  simp only [wska_at_sbk, wska_cand, wska_sbk, List.append_nil] at h1
  obtain ⟨w2, h2⟩ := scanSeq_run (src := WStk.cand) (dst := WStk.kbk) (self := WLbl.p1)
    (cont := WLbl.p2) rfl (by decide) tbl htb
    (q.map WSym.tok ++ WSym.sep :: iter ++ WSym.ssep :: (letter ++ WSym.ssep :: acc)) w1
    (wska [] [] sl sms.reverse
      (tbl ++ WSym.esep :: (q.map WSym.tok ++ WSym.sep :: iter
        ++ WSym.ssep :: (letter ++ WSym.ssep :: acc))) [] om [] [] []) rfl
  simp only [wska_at_kbk, wska_cand, wska_kbk, List.append_nil] at h2
  obtain ⟨w3, h3⟩ := scanRecS_run (src := WStk.cand) (dst := WStk.obk) (self := WLbl.p2)
    (cont := WLbl.p3) (done := WLbl.r0) rfl (by decide) q
    (iter ++ WSym.ssep :: (letter ++ WSym.ssep :: acc)) w2
    (wska [] tbl.reverse sl sms.reverse
      (q.map WSym.tok ++ WSym.sep :: iter ++ WSym.ssep :: (letter ++ WSym.ssep :: acc)) []
      om [] [] []) (by rw [wska_at_cand, List.append_assoc, List.cons_append])
  simp only [wska_at_obk, wska_cand, wska_obk, List.append_nil] at h3
  obtain ⟨w4, h4⟩ := scanStore_run (src := WStk.cand) (dst := WStk.pbk) (self := WLbl.p3)
    (cont := WLbl.p4) rfl (by decide) iter hit (letter ++ WSym.ssep :: acc) w3
    (wska [] tbl.reverse sl sms.reverse (iter ++ WSym.ssep :: (letter ++ WSym.ssep :: acc)) []
      om (q.map WSym.tok).reverse [] []) rfl
  simp only [wska_at_pbk, wska_cand, wska_pbk, List.append_nil] at h4
  obtain ⟨w5, h5⟩ := scanStore2_run (src := WStk.cand) (d1 := WStk.obk) (d2 := WStk.cbk)
    (self := WLbl.p4) (cont := WLbl.p5) rfl (by decide) (by decide) (by decide) letter hlt
    acc w4
    (wska [] tbl.reverse sl sms.reverse (letter ++ WSym.ssep :: acc) [] om
      (q.map WSym.tok).reverse [] iter.reverse) rfl
  simp only [wska_at_obk, wska_at_cbk, wska_cand, wska_obk, wska_cbk, List.append_nil] at h5
  refine ⟨w5, ?_⟩
  have hchain := RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans h1 h2) h3) h4) h5
  have hcount : sms.length + 1 + (tbl.length + 1) + (q.length + 1) + (iter.length + 1)
        + (letter.length + 1)
      = sms.length + tbl.length + q.length + iter.length + letter.length + 5 := by omega
  rw [← hcount]
  exact hchain

/-! ## The next head, and the slot run entered

The frame is rebuilt innermost part first, the table goes back on the store stack, the head goes
on the key stack — the declaration record and the letter, in that order, which is exactly
`edgeHead` — and the driver's own mark is written where the slot run's exit reads it. -/

theorem seqBuild_run (sms tbl iter letter acc : List WSym) (q : List Tok) (w : WSt) :
    RunsTo wProgram
        (sms.length + tbl.length + iter.length + 2 * letter.length + q.length + 11)
        (wcfg .p8 w (wska [] tbl.reverse [] sms.reverse acc letter.reverse []
          (letter.reverse ++ (q.map WSym.tok).reverse) [] iter.reverse))
        (wcfg .gcmp wStart (wska (q.map WSym.tok ++ letter) [] tbl []
          (WSym.gmark :: (sms ++ WSym.ssep :: (WSym.esep :: (iter
            ++ WSym.ssep :: (letter ++ WSym.ssep :: acc))))) [WSym.smark] [] [] [] [])) := by
  have h1 := step_pushc (k := WStk.cand) (x := WSym.ssep) (L := WLbl.p8) (L' := WLbl.p9) rfl w
    (wska [] tbl.reverse [] sms.reverse acc letter.reverse []
      (letter.reverse ++ (q.map WSym.tok).reverse) [] iter.reverse)
  simp only [wska_at_cand, wska_cand] at h1
  have h2 := xfer_run (src := WStk.cbk) (dst := WStk.cand) (self := WLbl.p9)
    (cont := WLbl.p10) (upd := fun w => { w with sym := none }) rfl (by decide)
    letter.reverse w
    (wska [] tbl.reverse [] sms.reverse (WSym.ssep :: acc) letter.reverse []
      (letter.reverse ++ (q.map WSym.tok).reverse) [] iter.reverse) rfl
  simp only [wska_at_cand, wska_cbk, wska_cand, List.reverse_reverse,
    List.length_reverse] at h2
  have h3 := step_pushc (k := WStk.cand) (x := WSym.ssep) (L := WLbl.p10) (L' := WLbl.p11) rfl
    { sym := none, eq := w.eq, hit := w.hit }
    (wska [] tbl.reverse [] sms.reverse (letter ++ WSym.ssep :: acc) [] []
      (letter.reverse ++ (q.map WSym.tok).reverse) [] iter.reverse)
  simp only [wska_at_cand, wska_cand] at h3
  have h4 := xfer_run (src := WStk.pbk) (dst := WStk.cand) (self := WLbl.p11)
    (cont := WLbl.p12) (upd := fun w => { w with sym := none }) rfl (by decide)
    iter.reverse { sym := none, eq := w.eq, hit := w.hit }
    (wska [] tbl.reverse [] sms.reverse (WSym.ssep :: (letter ++ WSym.ssep :: acc)) [] []
      (letter.reverse ++ (q.map WSym.tok).reverse) [] iter.reverse) rfl
  simp only [wska_at_cand, wska_pbk, wska_cand, List.reverse_reverse,
    List.length_reverse] at h4
  have h5 := step_pushc (k := WStk.cand) (x := WSym.esep) (L := WLbl.p12) (L' := WLbl.p13) rfl
    { sym := none, eq := w.eq, hit := w.hit }
    (wska [] tbl.reverse [] sms.reverse (iter ++ WSym.ssep :: (letter ++ WSym.ssep :: acc))
      [] [] (letter.reverse ++ (q.map WSym.tok).reverse) [] [])
  simp only [wska_at_cand, wska_cand] at h5
  have h6 := xfer_run (src := WStk.kbk) (dst := WStk.str) (self := WLbl.p13)
    (cont := WLbl.p14) (upd := fun w => { w with sym := none }) rfl (by decide)
    tbl.reverse { sym := none, eq := w.eq, hit := w.hit }
    (wska [] tbl.reverse [] sms.reverse
      (WSym.esep :: (iter ++ WSym.ssep :: (letter ++ WSym.ssep :: acc))) [] []
      (letter.reverse ++ (q.map WSym.tok).reverse) [] []) rfl
  simp only [wska_at_str, wska_kbk, wska_str, List.reverse_reverse, List.append_nil,
    List.length_reverse] at h6
  have h7 := step_pushc (k := WStk.cand) (x := WSym.ssep) (L := WLbl.p14) (L' := WLbl.p15) rfl
    { sym := none, eq := w.eq, hit := w.hit }
    (wska [] [] tbl sms.reverse
      (WSym.esep :: (iter ++ WSym.ssep :: (letter ++ WSym.ssep :: acc))) [] []
      (letter.reverse ++ (q.map WSym.tok).reverse) [] [])
  simp only [wska_at_cand, wska_cand] at h7
  have h8 := xfer_run (src := WStk.sbk) (dst := WStk.cand) (self := WLbl.p15)
    (cont := WLbl.p16) (upd := fun w => { w with sym := none }) rfl (by decide)
    sms.reverse { sym := none, eq := w.eq, hit := w.hit }
    (wska [] [] tbl sms.reverse
      (WSym.ssep :: (WSym.esep :: (iter ++ WSym.ssep :: (letter ++ WSym.ssep :: acc)))) [] []
      (letter.reverse ++ (q.map WSym.tok).reverse) [] []) rfl
  simp only [wska_at_cand, wska_sbk, wska_cand, List.reverse_reverse,
    List.length_reverse] at h8
  have h9 := step_pushc (k := WStk.cand) (x := WSym.gmark) (L := WLbl.p16) (L' := WLbl.p17) rfl
    { sym := none, eq := w.eq, hit := w.hit }
    (wska [] [] tbl []
      (sms ++ WSym.ssep :: (WSym.esep :: (iter ++ WSym.ssep :: (letter ++ WSym.ssep :: acc))))
      [] [] (letter.reverse ++ (q.map WSym.tok).reverse) [] [])
  simp only [wska_at_cand, wska_cand] at h9
  have h10 := xfer_run (src := WStk.obk) (dst := WStk.key) (self := WLbl.p17)
    (cont := WLbl.p18) (upd := fun _ => ({ sym := none, eq := true, hit := false } : WSt)) rfl
    (by decide) (letter.reverse ++ (q.map WSym.tok).reverse)
    { sym := none, eq := w.eq, hit := w.hit }
    (wska [] [] tbl []
      (WSym.gmark
        :: (sms ++ WSym.ssep :: (WSym.esep :: (iter ++ WSym.ssep :: (letter ++ WSym.ssep
          :: acc))))) [] [] (letter.reverse ++ (q.map WSym.tok).reverse) [] []) rfl
  simp only [wska_at_key, wska_obk, wska_key, List.append_nil, List.length_append,
    List.length_reverse, List.length_map] at h10
  rw [show (letter.reverse ++ (q.map WSym.tok).reverse).reverse = q.map WSym.tok ++ letter from
    by rw [List.reverse_append, List.reverse_reverse, List.reverse_reverse]] at h10
  have h11 := step_pushc (k := WStk.cbk) (x := WSym.smark) (L := WLbl.p18) (L' := WLbl.gcmp)
    rfl ({ sym := none, eq := true, hit := false } : WSt)
    (wska (q.map WSym.tok ++ letter) [] tbl []
      (WSym.gmark
        :: (sms ++ WSym.ssep :: (WSym.esep :: (iter ++ WSym.ssep :: (letter ++ WSym.ssep
          :: acc))))) [] [] [] [] [])
  simp only [wska_at_cbk, wska_cbk] at h11
  have c1 := RunsTo.trans (RunsTo.one h1) h2
  have c2 := RunsTo.trans c1 (RunsTo.one h3)
  have c3 := RunsTo.trans c2 h4
  have c4 := RunsTo.trans c3 (RunsTo.one h5)
  have c5 := RunsTo.trans c4 h6
  have c6 := RunsTo.trans c5 (RunsTo.one h7)
  have c7 := RunsTo.trans c6 h8
  have c8 := RunsTo.trans c7 (RunsTo.one h9)
  have c9 := RunsTo.trans c8 h10
  have hchain := RunsTo.trans c9 (RunsTo.one h11)
  have hcount : 1 + (letter.length + 1) + 1 + (iter.length + 1) + 1 + (tbl.length + 1) + 1
        + (sms.length + 1) + 1 + (letter.length + q.length + 1) + 1
      = sms.length + tbl.length + iter.length + 2 * letter.length + q.length + 11 := by omega
  rw [← hcount, wStart]
  exact hchain

/-! ## One declaration, from the driver's look to the driver's look

The frame is dismantled, the slot the last run produced is filed, this declaration's head is
assembled and the slot builder is run with the driver's exit mark — which brings the machine
back to the driver's own first label, with the new slot on the store stack and the records still
to come where the next look reads them. -/

theorem seqIter_run (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat) (γ : Nat)
    (W KQ NT ST SS : Nat) (q : Nat ⊕ Nat) (qs : List (Nat ⊕ Nat))
    (acc accOut sl om tail : List WSym) (w : WSt)
    (hom : (om = [] ∧ sl = [] ∧ accOut = acc)
      ∨ (om = [WSym.smark] ∧ accOut = WSym.dmark :: WSym.ssep :: (sl.reverse ++ acc)))
    (hK : (edgeHead q γ).length ≤ W)
    (hW : ∀ r ∈ A.edges.map encEdge, r.length ≤ W)
    (hKQ : ∀ p ∈ states, (encState p).length ≤ KQ)
    (hsz : ∀ e ∈ Obligation.edgesFrom A q γ, e.targets.length ≤ NT
      ∧ (encListWith encState e.targets).length ≤ ST ∧ (stateStore e.targets).length ≤ SS) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ slotBound states.length NT ST (stateStore states).length SS KQ W
            (A.edges.map encEdge).length (edgeStore A.edges).length
            (storeSyms (genRecs (edgeHead q γ) [] (A.edges.map encEdge)).reverse).length
            (Obligation.edgesFrom A q γ).length (edgeHead q γ).length
          + (2 * (stateStore states).length + 2 * (edgeStore A.edges).length
            + 2 * (stateStore qs).length + 3 * (encNat γ).length + 2 * (encState q).length
            + sl.length + 19) ∧
      RunsTo wProgram j
        (wcfg .p0 w (wska [] [] sl []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.esep
            :: (stateStore (q :: qs) ++ WSym.ssep
              :: (keySyms (encNat γ) ++ WSym.ssep :: (acc ++ WSym.esep :: tail))))) [] om
          [] [] []))
        (wcfg .p0 w' (wska [] [] (storeSyms ((edgeMasks states A q γ).map maskToks)) []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.esep
            :: (stateStore qs ++ WSym.ssep
              :: (keySyms (encNat γ) ++ WSym.ssep :: (accOut ++ WSym.esep :: tail))))) []
          [WSym.smark] [] [] [])) := by
  have hfr : ∀ (Y : List WSym), stateStore (q :: qs) ++ WSym.ssep :: Y
      = (encState q).map WSym.tok ++ WSym.sep :: stateStore qs ++ WSym.ssep :: Y := by
    intro Y
    rw [stateStore_cons]
  rw [hfr]
  have hlt : ∀ x ∈ keySyms (encNat γ), x ≠ WSym.ssep := by
    intro x hx
    obtain ⟨t, _, ht⟩ := List.mem_map.1 hx
    rw [← ht]
    exact fun hc => by simp at hc
  -- the frame, dismantled
  obtain ⟨w1, h1⟩ := seqTake_run (stateStore states) (edgeStore A.edges) (stateStore qs)
    (keySyms (encNat γ)) (acc ++ WSym.esep :: tail) sl om (encState q)
    (storeSyms_no_ssep _) (storeSyms_no_esep _) (storeSyms_no_ssep _) hlt w
  -- the slot the last run produced, filed
  obtain ⟨jm, wm, hjm, hm⟩ : ∃ (jm : Nat) (wm : WSt), jm ≤ sl.length + 3 ∧ RunsTo wProgram jm
      (wcfg .p5 w1 (wska [] (edgeStore A.edges).reverse sl (stateStore states).reverse
        (acc ++ WSym.esep :: tail) (keySyms (encNat γ)).reverse om
        ((keySyms (encNat γ)).reverse ++ ((encState q).map WSym.tok).reverse) []
        (stateStore qs).reverse))
      (wcfg .p8 wm (wska [] (edgeStore A.edges).reverse [] (stateStore states).reverse
        (accOut ++ WSym.esep :: tail) (keySyms (encNat γ)).reverse []
        ((keySyms (encNat γ)).reverse ++ ((encState q).map WSym.tok).reverse) []
        (stateStore qs).reverse)) := by
    rcases hom with ⟨ho, hs, ha⟩ | ⟨ho, ha⟩
    · subst ho
      subst hs
      subst ha
      exact ⟨1, _, by omega, RunsTo.one (step_popd_nil (L := WLbl.p5) (La := WLbl.p8)
        (Lb := WLbl.p6) rfl w1 _ rfl)⟩
    · subst ho
      subst ha
      have g1 := step_popd_cons (L := WLbl.p5) (La := WLbl.p8) (Lb := WLbl.p6) rfl w1
        (wska [] (edgeStore A.edges).reverse sl (stateStore states).reverse
          (acc ++ WSym.esep :: tail) (keySyms (encNat γ)).reverse [WSym.smark]
          ((keySyms (encNat γ)).reverse ++ ((encState q).map WSym.tok).reverse) []
          (stateStore qs).reverse) WSym.smark [] rfl
      rw [wska_out] at g1
      have g2 := xfer_run (src := WStk.str) (dst := WStk.cand) (self := WLbl.p6)
        (cont := WLbl.p7) (upd := fun w => { w with sym := none }) rfl (by decide) sl
        { w1 with sym := some WSym.smark }
        (wska [] (edgeStore A.edges).reverse sl (stateStore states).reverse
          (acc ++ WSym.esep :: tail) (keySyms (encNat γ)).reverse []
          ((keySyms (encNat γ)).reverse ++ ((encState q).map WSym.tok).reverse) []
          (stateStore qs).reverse) rfl
      simp only [wska_at_cand, wska_str, wska_cand] at g2
      have g3 := step_push2 (k := WStk.cand) (x := WSym.ssep) (y := WSym.dmark)
        (L := WLbl.p7) (L' := WLbl.p8) rfl { sym := none, eq := w1.eq, hit := w1.hit }
        (wska [] (edgeStore A.edges).reverse [] (stateStore states).reverse
          (sl.reverse ++ (acc ++ WSym.esep :: tail)) (keySyms (encNat γ)).reverse []
          ((keySyms (encNat γ)).reverse ++ ((encState q).map WSym.tok).reverse) []
          (stateStore qs).reverse)
      simp only [wska_at_cand, wska_cand] at g3
      rw [show WSym.dmark :: WSym.ssep :: (sl.reverse ++ (acc ++ WSym.esep :: tail))
          = (WSym.dmark :: WSym.ssep :: (sl.reverse ++ acc)) ++ WSym.esep :: tail from by
        rw [List.cons_append, List.cons_append, List.append_assoc]] at g3
      have gchain := RunsTo.trans (RunsTo.trans (RunsTo.one g1) g2) (RunsTo.one g3)
      exact ⟨_, _, by omega, gchain⟩
  -- the next head, assembled, and the slot builder entered
  have h2 := seqBuild_run (stateStore states) (edgeStore A.edges) (stateStore qs)
    (keySyms (encNat γ)) (accOut ++ WSym.esep :: tail) (encState q) wm
  rw [show (encState q).map WSym.tok ++ keySyms (encNat γ) = keySyms (edgeHead q γ) from by
    rw [edgeHead, keySyms, keySyms, List.map_append]] at h2
  -- that declaration's slot, with the driver's mark below the accumulator
  obtain ⟨j3, w3, hj3, h3⟩ := slot_cont states A q γ W KQ NT ST SS
    (WSym.esep :: (stateStore qs ++ WSym.ssep
      :: (keySyms (encNat γ) ++ WSym.ssep :: (accOut ++ WSym.esep :: tail))))
    [WSym.smark] (by simp) hK hW hKQ hsz
  have h4 := step_e6_smark w3
    (wska [] [] (storeSyms ((edgeMasks states A q γ).map maskToks)) []
      (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.esep
        :: (stateStore qs ++ WSym.ssep
          :: (keySyms (encNat γ) ++ WSym.ssep :: (accOut ++ WSym.esep :: tail)))))
      [WSym.smark] [] [] [] []) [] rfl
  simp only [wska_at_out, wska_cbk, wska_out] at h4
  have c1 := RunsTo.trans h1 hm
  have c2 := RunsTo.trans c1 h2
  have c3 := RunsTo.trans c2 h3
  have hchain := RunsTo.trans c3 (RunsTo.one h4)
  refine ⟨_, _, ?_, hchain⟩
  rw [keySyms_length] at *
  omega

/-! ## The declarations spent

The letter is dropped, the last slot filed, and the accumulated sequence laid on the store stack
in **declaration order** — one pass, which reverses the newest-first accumulator. The frozen
table and the declaration records go back in the frame. -/

theorem seqFinish_run (sms tbl letter acc accOut rest sl om : List WSym) (w : WSt)
    (hlt : ∀ x ∈ letter, x ≠ WSym.ssep) (hao : ∀ x ∈ accOut, x ≠ WSym.esep)
    (hom : (om = [] ∧ sl = [] ∧ accOut = acc)
      ∨ (om = [WSym.smark] ∧ accOut = WSym.dmark :: WSym.ssep :: (sl.reverse ++ acc))) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ 2 * letter.length + accOut.length + tbl.length + sms.length + sl.length + 11 ∧
      RunsTo wProgram j
        (wcfg .r0 w (wska [] tbl.reverse sl sms.reverse
          (letter ++ WSym.ssep :: (acc ++ WSym.esep :: rest)) [] om [] [] []))
        (whlt w' (wska [] [] accOut.reverse [] (sms ++ WSym.ssep :: (tbl ++ rest))
          [] [] [] [] [])) := by
  -- the letter, aside
  obtain ⟨w1, h1⟩ := scanStore_run (src := WStk.cand) (dst := WStk.obk) (self := WLbl.r0)
    (cont := WLbl.r1) rfl (by decide) letter hlt (acc ++ WSym.esep :: rest) w
    (wska [] tbl.reverse sl sms.reverse (letter ++ WSym.ssep :: (acc ++ WSym.esep :: rest)) []
      om [] [] []) rfl
  simp only [wska_at_obk, wska_cand, wska_obk, List.append_nil] at h1
  -- the last slot, filed
  obtain ⟨jm, wm, hjm, hm⟩ : ∃ (jm : Nat) (wm : WSt), jm ≤ sl.length + 3 ∧ RunsTo wProgram jm
      (wcfg .r1 w1 (wska [] tbl.reverse sl sms.reverse (acc ++ WSym.esep :: rest) [] om
        letter.reverse [] []))
      (wcfg .r4 wm (wska [] tbl.reverse [] sms.reverse (accOut ++ WSym.esep :: rest) [] []
        letter.reverse [] [])) := by
    rcases hom with ⟨ho, hs, ha⟩ | ⟨ho, ha⟩
    · subst ho
      subst hs
      subst ha
      exact ⟨1, _, by omega, RunsTo.one (step_popd_nil (L := WLbl.r1) (La := WLbl.r4)
        (Lb := WLbl.r2) rfl w1 _ rfl)⟩
    · subst ho
      subst ha
      have g1 := step_popd_cons (L := WLbl.r1) (La := WLbl.r4) (Lb := WLbl.r2) rfl w1
        (wska [] tbl.reverse sl sms.reverse (acc ++ WSym.esep :: rest) [] [WSym.smark]
          letter.reverse [] []) WSym.smark [] rfl
      rw [wska_out] at g1
      have g2 := xfer_run (src := WStk.str) (dst := WStk.cand) (self := WLbl.r2)
        (cont := WLbl.r3) (upd := fun w => { w with sym := none }) rfl (by decide) sl
        { w1 with sym := some WSym.smark }
        (wska [] tbl.reverse sl sms.reverse (acc ++ WSym.esep :: rest) [] []
          letter.reverse [] []) rfl
      simp only [wska_at_cand, wska_str, wska_cand] at g2
      have g3 := step_push2 (k := WStk.cand) (x := WSym.ssep) (y := WSym.dmark)
        (L := WLbl.r3) (L' := WLbl.r4) rfl { sym := none, eq := w1.eq, hit := w1.hit }
        (wska [] tbl.reverse [] sms.reverse (sl.reverse ++ (acc ++ WSym.esep :: rest)) [] []
          letter.reverse [] [])
      simp only [wska_at_cand, wska_cand] at g3
      rw [show WSym.dmark :: WSym.ssep :: (sl.reverse ++ (acc ++ WSym.esep :: rest))
          = (WSym.dmark :: WSym.ssep :: (sl.reverse ++ acc)) ++ WSym.esep :: rest from by
        rw [List.cons_append, List.cons_append, List.append_assoc]] at g3
      have gchain := RunsTo.trans (RunsTo.trans (RunsTo.one g1) g2) (RunsTo.one g3)
      exact ⟨_, _, by omega, gchain⟩
  -- the sequence, in order, on the store stack
  obtain ⟨w2, h2⟩ := scanSeq_run (src := WStk.cand) (dst := WStk.str) (self := WLbl.r4)
    (cont := WLbl.r5) rfl (by decide) accOut hao rest wm
    (wska [] tbl.reverse [] sms.reverse (accOut ++ WSym.esep :: rest) [] [] letter.reverse
      [] []) rfl
  simp only [wska_at_str, wska_cand, wska_str, List.append_nil] at h2
  -- the letter, dropped
  have h3 := drain_run (src := WStk.obk) (self := WLbl.r5) (cont := WLbl.r6) rfl
    letter.reverse w2
    (wska [] tbl.reverse accOut.reverse sms.reverse rest [] [] letter.reverse [] []) rfl
  simp only [wska_obk, List.length_reverse] at h3
  -- the table, and the declaration records, back in the frame
  have h4 := xfer_run (src := WStk.kbk) (dst := WStk.cand) (self := WLbl.r6)
    (cont := WLbl.r7) (upd := fun w => { w with sym := none }) rfl (by decide) tbl.reverse
    { sym := none, eq := w2.eq, hit := w2.hit }
    (wska [] tbl.reverse accOut.reverse sms.reverse rest [] [] [] [] []) rfl
  simp only [wska_at_cand, wska_kbk, wska_cand, List.reverse_reverse,
    List.length_reverse] at h4
  have h5 := step_pushc (k := WStk.cand) (x := WSym.ssep) (L := WLbl.r7) (L' := WLbl.r8) rfl
    { sym := none, eq := w2.eq, hit := w2.hit }
    (wska [] [] accOut.reverse sms.reverse (tbl ++ rest) [] [] [] [] [])
  simp only [wska_at_cand, wska_cand] at h5
  have h6 := xfer_run (src := WStk.sbk) (dst := WStk.cand) (self := WLbl.r8)
    (cont := WLbl.r9) (upd := fun w => { w with sym := none }) rfl (by decide) sms.reverse
    { sym := none, eq := w2.eq, hit := w2.hit }
    (wska [] [] accOut.reverse sms.reverse (WSym.ssep :: (tbl ++ rest)) [] [] [] [] []) rfl
  simp only [wska_at_cand, wska_sbk, wska_cand, List.reverse_reverse,
    List.length_reverse] at h6
  have h7 := step_hlt (L := WLbl.r9) rfl { sym := none, eq := w2.eq, hit := w2.hit }
    (wska [] [] accOut.reverse [] (sms ++ WSym.ssep :: (tbl ++ rest)) [] [] [] [] [])
  have c1 := RunsTo.trans h1 hm
  have c2 := RunsTo.trans c1 h2
  have c3 := RunsTo.trans c2 h3
  have c4 := RunsTo.trans c3 h4
  have c5 := RunsTo.trans c4 (RunsTo.one h5)
  have c6 := RunsTo.trans c5 h6
  have hchain := RunsTo.trans c6 (RunsTo.one h7)
  exact ⟨_, _, by omega, hchain⟩

/-! ## The whole sequence, one declaration at a time

The loop is the machine's own: each turn ends in the slot run, and the slot run's exit comes back
to the driver's look. The accumulator is newest-first, so the last pass lays the sequence down in
declaration order; what it denotes is `maskSeqSyms` of the declarations' edge masks, with one
slot per declaration — the empty ones included. -/

theorem seq_loop (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat) (γ : Nat)
    (NT ST SS KQ WG STL ME SLM SQ : Nat)
    (hW : ∀ r ∈ A.edges.map encEdge, r.length ≤ WG)
    (hKQ : ∀ p ∈ states, (encState p).length ≤ KQ) :
    ∀ (qs : List (Nat ⊕ Nat)) (acc accOut sl om rest : List WSym) (w : WSt),
      ((om = [] ∧ sl = [] ∧ accOut = acc)
        ∨ (om = [WSym.smark] ∧ accOut = WSym.dmark :: WSym.ssep :: (sl.reverse ++ acc))) →
      (∀ q ∈ qs, (edgeHead q γ).length ≤ WG ∧ (encState q).length ≤ KQ
        ∧ (storeSyms (genRecs (edgeHead q γ) [] (A.edges.map encEdge)).reverse).length ≤ STL
        ∧ (Obligation.edgesFrom A q γ).length ≤ ME
        ∧ (storeSyms ((edgeMasks states A q γ).map maskToks)).length ≤ SLM
        ∧ (∀ e ∈ Obligation.edgesFrom A q γ, e.targets.length ≤ NT
            ∧ (encListWith encState e.targets).length ≤ ST
            ∧ (stateStore e.targets).length ≤ SS)) →
      (stateStore qs).length ≤ (stateStore states).length →
      sl.length ≤ SLM → (∀ x ∈ accOut, x ≠ WSym.esep) →
      accOut.length + (maskSeqSyms (qs.map fun q => edgeMasks states A q γ)).length ≤ SQ →
      ∃ (j : Nat) (w' : WSt),
        j ≤ qs.length * seqStepBound states.length NT ST (stateStore states).length SS KQ WG
              (A.edges.map encEdge).length (edgeStore A.edges).length STL ME
              (encNat γ).length SLM
            + seqFinishBound (stateStore states).length (edgeStore A.edges).length
              (encNat γ).length SLM SQ ∧
        RunsTo wProgram j
          (wcfg .p0 w (wska [] [] sl []
            (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.esep
              :: (stateStore qs ++ WSym.ssep
                :: (keySyms (encNat γ) ++ WSym.ssep :: (acc ++ WSym.esep :: rest))))) [] om
            [] [] []))
          (whlt w' (wska [] []
            (accOut.reverse ++ maskSeqSyms (qs.map fun q => edgeMasks states A q γ)) []
            (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ rest)) [] [] [] [] [])) := by
  have hlt : ∀ x ∈ keySyms (encNat γ), x ≠ WSym.ssep := by
    intro x hx
    obtain ⟨t, _, ht⟩ := List.mem_map.1 hx
    rw [← ht]
    exact fun hc => by simp at hc
  intro qs
  induction qs with
  | nil =>
    intro acc accOut sl om rest w hom _ _ hsl hao hSQ
    rw [show stateStore ([] : List (Nat ⊕ Nat)) = [] from rfl, List.nil_append]
    simp only [List.map_nil, maskSeqSyms_nil, List.append_nil, List.length_nil,
      Nat.zero_mul, Nat.zero_add] at hSQ ⊢
    -- the declaration records and the table parked, and no declaration left
    obtain ⟨w1, h1⟩ := scanStore_run (src := WStk.cand) (dst := WStk.sbk) (self := WLbl.p0)
      (cont := WLbl.p1) rfl (by decide) (stateStore states) (storeSyms_no_ssep _)
      (edgeStore A.edges ++ WSym.esep :: WSym.ssep
        :: (keySyms (encNat γ) ++ WSym.ssep :: (acc ++ WSym.esep :: rest))) w
      (wska [] [] sl []
        (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.esep :: WSym.ssep
          :: (keySyms (encNat γ) ++ WSym.ssep :: (acc ++ WSym.esep :: rest)))) [] om
        [] [] []) rfl
    simp only [wska_at_sbk, wska_cand, wska_sbk, List.append_nil] at h1
    obtain ⟨w2, h2⟩ := scanSeq_run (src := WStk.cand) (dst := WStk.kbk) (self := WLbl.p1)
      (cont := WLbl.p2) rfl (by decide) (edgeStore A.edges) (storeSyms_no_esep _)
      (WSym.ssep :: (keySyms (encNat γ) ++ WSym.ssep :: (acc ++ WSym.esep :: rest))) w1
      (wska [] [] sl (stateStore states).reverse
        (edgeStore A.edges ++ WSym.esep :: WSym.ssep
          :: (keySyms (encNat γ) ++ WSym.ssep :: (acc ++ WSym.esep :: rest))) [] om
        [] [] []) rfl
    simp only [wska_at_kbk, wska_cand, wska_kbk, List.append_nil] at h2
    have h3 := step_scanRecS_ssep (L := WLbl.p2) (src := WStk.cand) (dst := WStk.obk)
      (self := WLbl.p2) (cont := WLbl.p3) (done := WLbl.r0) rfl w2
      (wska [] (edgeStore A.edges).reverse sl (stateStore states).reverse
        (WSym.ssep :: (keySyms (encNat γ) ++ WSym.ssep :: (acc ++ WSym.esep :: rest))) [] om
        [] [] []) (keySyms (encNat γ) ++ WSym.ssep :: (acc ++ WSym.esep :: rest))
      (wska_at_cand ..)
    rw [wska_cand] at h3
    obtain ⟨j4, w4, hj4, h4⟩ := seqFinish_run (stateStore states) (edgeStore A.edges)
      (keySyms (encNat γ)) acc accOut rest sl om { w2 with sym := some WSym.ssep } hlt hao hom
    have c1 := RunsTo.trans h1 h2
    have c2 := RunsTo.trans c1 (RunsTo.one h3)
    have hchain := RunsTo.trans c2 h4
    refine ⟨_, _, ?_, hchain⟩
    simp only [seqFinishBound, keySyms_length] at hj4 ⊢
    omega
  | cons q qs ih =>
    intro acc accOut sl om rest w hom hq hiter hsl hao hSQ
    obtain ⟨hhd, hkq, hstl, hme, hslm, hsz⟩ := hq q (List.mem_cons_self ..)
    have hiter' : (stateStore qs).length ≤ (stateStore states).length := by
      rw [stateStore_cons, List.length_append, List.length_cons] at hiter
      omega
    -- this declaration's slot, and the driver back at its look
    obtain ⟨j1, w1, hj1, h1⟩ := seqIter_run states A γ WG KQ NT ST SS q qs acc accOut sl om
      rest w hom hhd hW hKQ hsz
    -- and the rest of them
    obtain ⟨j2, w2, hj2, h2⟩ := ih accOut
      (WSym.dmark :: WSym.ssep
        :: ((storeSyms ((edgeMasks states A q γ).map maskToks)).reverse ++ accOut))
      (storeSyms ((edgeMasks states A q γ).map maskToks)) [WSym.smark] rest w1
      (Or.inr ⟨rfl, rfl⟩) (fun p hp => hq p (List.mem_cons_of_mem q hp)) hiter' hslm
      (by
        intro x hx
        rcases List.mem_cons.1 hx with hx | hx
        · rw [hx]; exact fun hc => by simp at hc
        · rcases List.mem_cons.1 hx with hx | hx
          · rw [hx]; exact fun hc => by simp at hc
          · rcases List.mem_append.1 hx with hx | hx
            · exact storeSyms_no_esep _ x (List.mem_reverse.1 hx)
            · exact hao x hx)
      (by
        rw [List.map_cons, maskSeqSyms_cons_length] at hSQ
        simp only [List.length_cons, List.length_append, List.length_reverse]
        omega)
    have hres : (WSym.dmark :: WSym.ssep
            :: ((storeSyms ((edgeMasks states A q γ).map maskToks)).reverse ++ accOut)).reverse
          ++ maskSeqSyms (qs.map fun p => edgeMasks states A p γ)
        = accOut.reverse ++ maskSeqSyms ((q :: qs).map fun p => edgeMasks states A p γ) := by
      rw [List.map_cons, maskSeqSyms_cons, List.reverse_cons, List.reverse_cons,
        List.reverse_append, List.reverse_reverse]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [hres] at h2
    have hchain := RunsTo.trans h1 h2
    refine ⟨_, _, ?_, hchain⟩
    have hmono := slotBound_mono (W := states.length) (NT := NT) (ST := ST)
      (SM := (stateStore states).length) (SS := SS) (KQ := KQ) (WG := WG)
      (N := (A.edges.map encEdge).length) (SL := (edgeStore A.edges).length)
      hstl hme hhd
    simp only [List.length_cons, Nat.succ_mul, seqStepBound] at hj2 ⊢
    omega

/-! ## The producer

Given the frozen encoded edge store, the declaration records twice — the copy that is handed back
and the copy the loop reads — and the encoded letter, the machine produces exactly the serialized
mask sequence a layer run reads: `maskSeqSyms` of every declaration's `edgeMasks`, one slot per
declaration in declaration order. **No mask is supplied**: every mask in the output is written by
the converter from a record of the store the machine was handed, and every head is built at
runtime from a declaration record and the letter. -/

theorem maskSeq_machine (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat) (γ : Nat)
    (NT ST SS KQ WG STL ME SLM SQ : Nat) (rest : List WSym) (w : WSt)
    (hW : ∀ r ∈ A.edges.map encEdge, r.length ≤ WG)
    (hKQ : ∀ p ∈ states, (encState p).length ≤ KQ)
    (hq : ∀ q ∈ states, (edgeHead q γ).length ≤ WG ∧ (encState q).length ≤ KQ
      ∧ (storeSyms (genRecs (edgeHead q γ) [] (A.edges.map encEdge)).reverse).length ≤ STL
      ∧ (Obligation.edgesFrom A q γ).length ≤ ME
      ∧ (storeSyms ((edgeMasks states A q γ).map maskToks)).length ≤ SLM
      ∧ (∀ e ∈ Obligation.edgesFrom A q γ, e.targets.length ≤ NT
          ∧ (encListWith encState e.targets).length ≤ ST
          ∧ (stateStore e.targets).length ≤ SS))
    (hSQ : (maskSeqSyms (states.map fun q => edgeMasks states A q γ)).length ≤ SQ) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ seqBound states.length NT ST (stateStore states).length SS KQ WG
            (A.edges.map encEdge).length (edgeStore A.edges).length STL ME
            (encNat γ).length SLM SQ ∧
      RunsTo wProgram j
        (wcfg .p0 w (wska [] [] [] []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.esep
            :: (stateStore states ++ WSym.ssep
              :: (keySyms (encNat γ) ++ WSym.ssep :: WSym.esep :: rest)))) [] []
          [] [] []))
        (whlt w' (wska [] [] (maskSeqSyms (states.map fun q => edgeMasks states A q γ)) []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ rest)) [] [] [] [] [])) := by
  obtain ⟨j, w', hj, h⟩ := seq_loop states A γ NT ST SS KQ WG STL ME SLM SQ hW hKQ states
    [] [] [] [] rest w (Or.inl ⟨rfl, rfl, rfl⟩) hq (le_refl _) (by simp) (by simp)
    (by simpa using hSQ)
  simp only [List.reverse_nil, List.nil_append] at h
  exact ⟨j, w', by simp only [seqBound]; exact hj, h⟩

end Silmaril.Proofs.Computability.Pds.Store
