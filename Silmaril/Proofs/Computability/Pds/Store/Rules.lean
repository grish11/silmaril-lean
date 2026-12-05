module

public import Silmaril.Proofs.Computability.Pds.Store.Cands

/-!
# The counted rule list, driven on the machine

A system is a counted list of rules. This module runs every one of them against the **same frozen
edge store**, on the same `FinTM2`: one turn a rule, the candidate records each rule's serializer
writes prepended to an accumulator the frame carries, and the list's own unary count saying when
to stop.

Three things make the turn work without Lean's help. The rule's **own** target count says where
the rule's bytes end — no separator is inserted between rules, and the boundary is found by the
machine that ran the rule. The driver's own **mark** stands between the rules still to run and the
accumulator, so the accumulator is reachable without knowing how long the rules are. And the
identity accumulator each rule's fold starts from is **written on the machine**, one clear bit per
declaration record, as those records go back on the frame.

What the run halts with is the system's candidate store: exactly `Saturation.satCandidates`'
edges, member for member.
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

/-! ## The steps the driver's own turn takes -/

theorem step_dv3 (w : WSt) (s : WStk → List WSym) :
    TM2.step wProgram (wcfg .dv3 w s)
      = some (wcfg .dv4 { w with sym := (s .cand).head? }
          (Function.update s .cand (s .cand).tail)) := by
  show some (TM2.stepAux (wProgram .dv3) w s) = _
  simp only [wProgram, TM2.stepAux]
  rfl

theorem step_dv4_u (w : WSt) (s : WStk → List WSym) (xs : List WSym)
    (h : s .cand = WSym.tok Tok.u :: xs) :
    TM2.step wProgram (wcfg .dv4 w s)
      = some (wcfg .dv5 { w with sym := some (WSym.tok Tok.u) }
          (Function.update s .cand xs)) := by
  show some (TM2.stepAux (wProgram .dv4) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, beq_self_eq_true, Bool.cond_true]
  rfl

/-- **The list is spent**: the count's terminator goes back, so the record store keeps its shape,
and the driver finishes without reading a rule. -/
theorem step_dv4_s (w : WSt) (s : WStk → List WSym) (xs : List WSym)
    (h : s .cand = WSym.tok Tok.s :: xs) :
    TM2.step wProgram (wcfg .dv4 w s)
      = some (wcfg .df0 { w with sym := some (WSym.tok Tok.s) } s) := by
  show some (TM2.stepAux (wProgram .dv4) w s) = _
  have hb : ((some (WSym.tok Tok.s) == some (WSym.tok Tok.u)) = false) := by decide
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, hb, Option.getD_some, Function.update_idem, Function.update_self]
  rw [← h, upd_id]
  rfl

theorem step_dv13 (w : WSt) (s : WStk → List WSym) :
    TM2.step wProgram (wcfg .dv13 w s)
      = some (wcfg .dv14 w (Function.update (Function.update s .cand (WSym.ssep :: s .cand))
          .str (WSym.sep :: s .str))) := by
  show some (TM2.stepAux (wProgram .dv13) w s) = _
  simp only [wProgram, TM2.stepAux,
    Function.update_of_ne (by decide : WStk.str ≠ WStk.cand)]
  rfl

theorem step_dv14_nil (w : WSt) (s : WStk → List WSym) (h : s .sbk = []) :
    TM2.step wProgram (wcfg .dv14 w s) = some (wcfg .lp0 { w with sym := none } s) := by
  show some (TM2.stepAux (wProgram .dv14) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_nil, List.tail_nil]
  rw [upd_self h]
  rfl

/-- A record's separator: that declaration's own clear bit of the identity accumulator. -/
theorem step_dv14_sep (w : WSt) (s : WStk → List WSym) (xs : List WSym)
    (h : s .sbk = WSym.sep :: xs) :
    TM2.step wProgram (wcfg .dv14 w s)
      = some (wcfg .dv14 { w with sym := some WSym.sep }
          (Function.update (Function.update (Function.update s .sbk xs) .cand
            (WSym.sep :: s .cand)) .str (WSym.tok Tok.u :: s .str))) := by
  show some (TM2.stepAux (wProgram .dv14) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, Option.getD_some, beq_self_eq_true, Bool.cond_true,
    Function.update_of_ne (by decide : WStk.cand ≠ WStk.sbk),
    Function.update_of_ne (by decide : WStk.str ≠ WStk.sbk),
    Function.update_of_ne (by decide : WStk.str ≠ WStk.cand)]
  rfl

theorem step_dv14_other (w : WSt) (s : WStk → List WSym) (x : WSym) (xs : List WSym)
    (h : s .sbk = x :: xs) (hx : x ≠ WSym.sep) :
    TM2.step wProgram (wcfg .dv14 w s)
      = some (wcfg .dv14 { w with sym := some x }
          (Function.update (Function.update s .sbk xs) .cand (x :: s .cand))) := by
  show some (TM2.stepAux (wProgram .dv14) w s) = _
  have hb : ((some x == some WSym.sep) = false) := by
    simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
    exact hx
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, Option.getD_some, hb,
    Function.update_of_ne (by decide : WStk.cand ≠ WStk.sbk)]
  rfl

/-! ## The identity accumulator, written as the declaration records go back

The driver hands the declaration records back to the frame one symbol at a time, and writes one
clear bit of the next rule's own accumulator per record it passes. That accumulator is
`Obligation.joinStart`'s serialization — `zeroStore_syms` — so no rule's fold has to be given its
starting point from outside. -/

/-- One separator a record: a store's separators count its records. -/
theorem storeSyms_count_sep (rs : List (List Tok)) :
    (storeSyms rs).count WSym.sep = rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have h0 : (r.map WSym.tok).count WSym.sep = 0 := by
      rw [List.count_eq_zero]
      intro hx
      obtain ⟨t, _, ht⟩ := List.mem_map.1 hx
      exact absurd ht (by simp)
    rw [storeSyms, List.flatMap_cons, ← storeSyms, List.count_append, recSyms,
      List.count_append, h0, ih, List.length_cons]
    simp
    omega

/-- **The records back, and the identity written.** Everything parked on the scan stack goes back
onto the frame in order, and one clear bit lands on the store stack for each record separator that
passes — so what the next rule's fold starts from is built by the same pass that restores the
frame. -/
theorem dv14_run : ∀ (xs ca st : List WSym) (w : WSt)
    (ky kb cb ou ob np pb : List WSym),
    ∃ (w' : WSt), RunsTo wProgram (xs.length + 1)
      (wcfg .dv14 w (wska ky kb st xs ca cb ou ob np pb))
      (wcfg .lp0 w' (wska ky kb
        (List.replicate (xs.count WSym.sep) (WSym.tok Tok.u) ++ st) [] (xs.reverse ++ ca)
        cb ou ob np pb)) := by
  intro xs
  induction xs with
  | nil =>
    intro ca st w ky kb cb ou ob np pb
    refine ⟨{ w with sym := none }, ?_⟩
    have h := step_dv14_nil w (wska ky kb st [] ca cb ou ob np pb) (wska_at_sbk ..)
    simpa only [List.length_nil, Nat.zero_add, List.count_nil, List.replicate_zero,
      List.nil_append, List.reverse_nil] using RunsTo.one h
  | cons x xs ih =>
    intro ca st w ky kb cb ou ob np pb
    by_cases hx : x = WSym.sep
    · subst hx
      obtain ⟨w', hrest⟩ := ih (WSym.sep :: ca) (WSym.tok Tok.u :: st)
        { w with sym := some WSym.sep } ky kb cb ou ob np pb
      refine ⟨w', ?_⟩
      have h := step_dv14_sep w (wska ky kb st (WSym.sep :: xs) ca cb ou ob np pb) xs
        (wska_at_sbk ..)
      simp only [wska_at_cand, wska_at_str, wska_sbk, wska_cand, wska_str] at h
      have hchain := RunsTo.trans (RunsTo.one h) hrest
      have hcount : (WSym.sep :: xs).count WSym.sep = xs.count WSym.sep + 1 := by
        rw [List.count_cons]
        simp
      have harith : (WSym.sep :: xs).length + 1 = 1 + (xs.length + 1) := by
        rw [List.length_cons]; omega
      rw [harith, hcount, List.replicate_succ', List.append_assoc, List.cons_append,
        List.nil_append, List.reverse_cons, List.append_assoc, List.cons_append,
        List.nil_append]
      exact hchain
    · obtain ⟨w', hrest⟩ := ih (x :: ca) st { w with sym := some x } ky kb cb ou ob np pb
      refine ⟨w', ?_⟩
      have h := step_dv14_other w (wska ky kb st (x :: xs) ca cb ou ob np pb) x xs
        (wska_at_sbk ..) hx
      simp only [wska_at_cand, wska_sbk, wska_cand] at h
      have hchain := RunsTo.trans (RunsTo.one h) hrest
      have hcount : (x :: xs).count WSym.sep = xs.count WSym.sep := by
        rw [List.count_cons]
        simp [hx]
      have harith : (x :: xs).length + 1 = 1 + (xs.length + 1) := by
        rw [List.length_cons]; omega
      rw [harith, hcount, List.reverse_cons, List.append_assoc, List.cons_append,
        List.nil_append]
      exact hchain

/-! ## One turn of the driver

Three passes make a turn. The **dig** parks the declaration records and the frozen table, drops
the rule just run from the record store, and moves the rules still to run aside, which brings the
list's own count to the top of the frame. The **turn** reads one unit of that count, prepends the
records the rule's serializer just wrote to the accumulator, and rebuilds the frame with the next
rule's identity accumulator written on the way. The **finish** reads the count spent, lays the
whole accumulator on the store stack and hands the frame back. -/

/-- Tokens are never a mark: the rules still to run cannot hide the driver's own. -/
theorem map_tok_ne_mark (ts : List Tok) (m : WSym) (hm : ∀ t : Tok, m ≠ WSym.tok t) :
    ∀ x ∈ ts.map WSym.tok, x ≠ m := by
  intro x hx
  obtain ⟨t, _, ht⟩ := List.mem_map.1 hx
  rw [← ht]
  exact fun hc => (hm t) hc.symm

/-- **The dig**: from the serializer's own exit to the count, with the spent rule dropped. -/
theorem driverDig_run (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (source pop : Nat) (st rsy rest : List WSym) (w : WSt)
    (hrsy : ∀ x ∈ rsy, x ≠ WSym.pmark) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ (stateStore states).length + (edgeStore A.edges).length + rsy.length
            + ((encNat source ++ encNat pop).map WSym.tok).length + 5 ∧
      RunsTo wProgram j
        (wcfg .dr0 w (wska [] [] st []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.ssep
            :: ((encNat source ++ encNat pop).map WSym.tok
              ++ (WSym.tok Tok.s :: (rsy ++ WSym.pmark :: rest))))) [] [] [] [] []))
        (wcfg .dv4 w' (wska [] [] st (stateStore states).reverse rest rsy.reverse []
          (edgeStore A.edges).reverse [] [])) := by
  have hsplit : (encNat source ++ encNat pop).map WSym.tok
        ++ (WSym.tok Tok.s :: (rsy ++ WSym.pmark :: rest))
      = (encNat source).map WSym.tok
          ++ ((encNat pop).map WSym.tok
            ++ ((encNat 0).map WSym.tok ++ (rsy ++ WSym.pmark :: rest))) := by
    simp only [List.map_append, List.append_assoc, encNat_zero_map, List.singleton_append]
  rw [hsplit]
  obtain ⟨w0, h0⟩ := scanStore_run (src := WStk.cand) (dst := WStk.sbk) (self := WLbl.dr0)
    (cont := WLbl.dr1) rfl (by decide) (stateStore states) (storeSyms_no_ssep _)
    (edgeStore A.edges ++ WSym.ssep :: ((encNat source).map WSym.tok
      ++ ((encNat pop).map WSym.tok
        ++ ((encNat 0).map WSym.tok ++ (rsy ++ WSym.pmark :: rest))))) w
    (wska [] [] st []
      (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.ssep
        :: ((encNat source).map WSym.tok
          ++ ((encNat pop).map WSym.tok
            ++ ((encNat 0).map WSym.tok ++ (rsy ++ WSym.pmark :: rest)))))) [] [] [] [] []) rfl
  simp only [wska_at_sbk, wska_cand, wska_sbk, List.append_nil] at h0
  obtain ⟨w1, h1⟩ := scanStore_run (src := WStk.cand) (dst := WStk.obk) (self := WLbl.dr1)
    (cont := WLbl.dr2) rfl (by decide) (edgeStore A.edges) (storeSyms_no_ssep _)
    ((encNat source).map WSym.tok ++ ((encNat pop).map WSym.tok
      ++ ((encNat 0).map WSym.tok ++ (rsy ++ WSym.pmark :: rest)))) w0
    (wska [] [] st (stateStore states).reverse
      (edgeStore A.edges ++ WSym.ssep :: ((encNat source).map WSym.tok
        ++ ((encNat pop).map WSym.tok
          ++ ((encNat 0).map WSym.tok ++ (rsy ++ WSym.pmark :: rest))))) [] [] [] [] []) rfl
  simp only [wska_at_obk, wska_cand, wska_obk, List.append_nil] at h1
  obtain ⟨w2, h2⟩ := dropNum_run (src := WStk.cand) (self := WLbl.dr2) (cont := WLbl.dr3) rfl
    source _ w1
    (wska [] [] st (stateStore states).reverse
      ((encNat source).map WSym.tok ++ ((encNat pop).map WSym.tok
        ++ ((encNat 0).map WSym.tok ++ (rsy ++ WSym.pmark :: rest)))) [] []
      (edgeStore A.edges).reverse [] []) rfl
  simp only [wska_cand] at h2
  obtain ⟨w3, h3⟩ := dropNum_run (src := WStk.cand) (self := WLbl.dr3) (cont := WLbl.dr4) rfl
    pop _ w2
    (wska [] [] st (stateStore states).reverse
      ((encNat pop).map WSym.tok ++ ((encNat 0).map WSym.tok ++ (rsy ++ WSym.pmark :: rest)))
      [] [] (edgeStore A.edges).reverse [] []) rfl
  simp only [wska_cand] at h3
  obtain ⟨w4, h4⟩ := dropNum_run (src := WStk.cand) (self := WLbl.dr4) (cont := WLbl.dv2) rfl
    0 _ w3
    (wska [] [] st (stateStore states).reverse
      ((encNat 0).map WSym.tok ++ (rsy ++ WSym.pmark :: rest)) [] []
      (edgeStore A.edges).reverse [] []) rfl
  simp only [wska_cand] at h4
  have h5 := scanUntil_run (m := WSym.pmark) (src := WStk.cand) (dst := WStk.cbk)
    (self := WLbl.dv2) (cont := WLbl.dv3) rfl (by decide) rsy (WSym.pmark :: rest) w4
    (wska [] [] st (stateStore states).reverse (rsy ++ WSym.pmark :: rest) [] []
      (edgeStore A.edges).reverse [] []) rfl hrsy (by intro y hy; simp at hy; exact hy.symm)
  simp only [wska_at_cbk, wska_cand, wska_cbk, List.append_nil] at h5
  have h6 := step_dv3 { w4 with sym := some WSym.pmark }
    (wska [] [] st (stateStore states).reverse (WSym.pmark :: rest) rsy.reverse []
      (edgeStore A.edges).reverse [] [])
  simp only [wska_at_cand, wska_cand, List.head?_cons, List.tail_cons] at h6
  refine ⟨_, _, ?_, RunsTo.trans h0 (RunsTo.trans h1 (RunsTo.trans h2 (RunsTo.trans h3
    (RunsTo.trans h4 (RunsTo.trans h5 (RunsTo.one h6))))))⟩
  have hsp : ((encNat source ++ encNat pop).map WSym.tok).length = source + pop + 2 := by
    simp only [List.length_map, List.length_append, encNat, List.length_replicate,
      List.length_singleton]
    omega
  rw [hsp]
  omega

/-- **The entry**: the same dig with no spent rule to drop. -/
theorem driverEntry_run (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (st rsy rest : List WSym) (w : WSt) (hrsy : ∀ x ∈ rsy, x ≠ WSym.pmark) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ ruleListEntryBound (stateStore states).length (edgeStore A.edges).length rsy.length ∧
      RunsTo wProgram j
        (wcfg .dv0 w (wska [] [] st []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.ssep
            :: (rsy ++ WSym.pmark :: rest))) [] [] [] [] []))
        (wcfg .dv4 w' (wska [] [] st (stateStore states).reverse rest rsy.reverse []
          (edgeStore A.edges).reverse [] [])) := by
  obtain ⟨w0, h0⟩ := scanStore_run (src := WStk.cand) (dst := WStk.sbk) (self := WLbl.dv0)
    (cont := WLbl.dv1) rfl (by decide) (stateStore states) (storeSyms_no_ssep _)
    (edgeStore A.edges ++ WSym.ssep :: (rsy ++ WSym.pmark :: rest)) w
    (wska [] [] st []
      (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.ssep
        :: (rsy ++ WSym.pmark :: rest))) [] [] [] [] []) rfl
  simp only [wska_at_sbk, wska_cand, wska_sbk, List.append_nil] at h0
  obtain ⟨w1, h1⟩ := scanStore_run (src := WStk.cand) (dst := WStk.obk) (self := WLbl.dv1)
    (cont := WLbl.dv2) rfl (by decide) (edgeStore A.edges) (storeSyms_no_ssep _)
    (rsy ++ WSym.pmark :: rest) w0
    (wska [] [] st (stateStore states).reverse
      (edgeStore A.edges ++ WSym.ssep :: (rsy ++ WSym.pmark :: rest)) [] [] [] [] []) rfl
  simp only [wska_at_obk, wska_cand, wska_obk, List.append_nil] at h1
  have h5 := scanUntil_run (m := WSym.pmark) (src := WStk.cand) (dst := WStk.cbk)
    (self := WLbl.dv2) (cont := WLbl.dv3) rfl (by decide) rsy (WSym.pmark :: rest) w1
    (wska [] [] st (stateStore states).reverse (rsy ++ WSym.pmark :: rest) [] []
      (edgeStore A.edges).reverse [] []) rfl hrsy (by intro y hy; simp at hy; exact hy.symm)
  simp only [wska_at_cbk, wska_cand, wska_cbk, List.append_nil] at h5
  have h6 := step_dv3 { w1 with sym := some WSym.pmark }
    (wska [] [] st (stateStore states).reverse (WSym.pmark :: rest) rsy.reverse []
      (edgeStore A.edges).reverse [] [])
  simp only [wska_at_cand, wska_cand, List.head?_cons, List.tail_cons] at h6
  refine ⟨_, _, ?_, RunsTo.trans h0 (RunsTo.trans h1 (RunsTo.trans h5 (RunsTo.one h6)))⟩
  simp only [ruleListEntryBound]
  omega

/-- `xfer_run` with the state it ends in hidden, so a chain of transfers reads as the frame work
it is. -/
theorem xfer_cfg {src dst : WStk} {self cont : WLbl} {upd : WSt → WSt}
    (hL : wProgram self = xfer src dst self cont upd) (hne : src ≠ dst)
    (xs : List WSym) (w : WSt) (s : WStk → List WSym) (h : s src = xs) :
    ∃ (w' : WSt), RunsTo wProgram (xs.length + 1) (wcfg self w s)
      (wcfg cont w' (Function.update (Function.update s src []) dst (xs.reverse ++ s dst))) :=
  ⟨_, xfer_run hL hne xs w s h⟩

/-- The declaration store's separators count the declarations. -/
theorem stateStore_count_sep (states : List (Nat ⊕ Nat)) :
    (stateStore states).count WSym.sep = states.length := by
  rw [stateStore, storeSyms_count_sep, List.length_map]

/-- **One turn**: one unit of the list's count read, the records the rule just produced prepended
to the accumulator, the frame rebuilt — and the next rule's identity accumulator written on the
store stack as the declaration records go back. -/
theorem driverTurn_run (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (m : Nat) (st acc rsy tail : List WSym) (w : WSt) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ 2 * m + 2 * st.length + rsy.length + (edgeStore A.edges).length
            + (stateStore states).length + 12 ∧
      RunsTo wProgram j
        (wcfg .dv4 w (wska [] [] st (stateStore states).reverse
          ((encNat (m + 1)).map WSym.tok ++ (acc ++ WSym.ssep :: tail)) rsy.reverse []
          (edgeStore A.edges).reverse [] []))
        (wcfg .lp0 w' (wska [] [] (storeSyms [maskToks (maskFor states [])]) []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.ssep
            :: (rsy ++ WSym.pmark
              :: ((encNat m).map WSym.tok ++ (st ++ (acc ++ WSym.ssep :: tail)))))) [] [] [] []
          [])) := by
  -- the count: one unit of it spent on this rule
  have h0 := step_dv4_u w
    (wska [] [] st (stateStore states).reverse
      ((encNat (m + 1)).map WSym.tok ++ (acc ++ WSym.ssep :: tail)) rsy.reverse []
      (edgeStore A.edges).reverse [] [])
    ((encNat m).map WSym.tok ++ (acc ++ WSym.ssep :: tail))
    (by rw [wska_at_cand, encNat_succ_map, List.cons_append])
  simp only [wska_cand] at h0
  obtain ⟨w1, h1⟩ := moveNum_run (src := WStk.cand) (dst := WStk.kbk) (self := WLbl.dv5)
    (cont := WLbl.dv6) rfl (by decide) m (acc ++ WSym.ssep :: tail)
    { w with sym := some (WSym.tok Tok.u) }
    (wska [] [] st (stateStore states).reverse
      ((encNat m).map WSym.tok ++ (acc ++ WSym.ssep :: tail)) rsy.reverse []
      (edgeStore A.edges).reverse [] []) rfl
  simp only [wska_at_kbk, wska_cand, wska_kbk, List.append_nil] at h1
  -- the records the rule just wrote, prepended to the accumulator
  obtain ⟨w2, h2⟩ := xfer_cfg (src := WStk.str) (dst := WStk.npre) (self := WLbl.dv6)
    (cont := WLbl.dv7) (upd := fun w => { w with sym := none }) rfl (by decide) st w1
    (wska [] ((encNat m).map WSym.tok).reverse st (stateStore states).reverse
      (acc ++ WSym.ssep :: tail) rsy.reverse [] (edgeStore A.edges).reverse [] []) rfl
  simp only [wska_at_npre, wska_str, wska_npre, List.append_nil] at h2
  obtain ⟨w3, h3⟩ := xfer_cfg (src := WStk.npre) (dst := WStk.cand) (self := WLbl.dv7)
    (cont := WLbl.dv8) (upd := fun w => { w with sym := none }) rfl (by decide) st.reverse w2
    (wska [] ((encNat m).map WSym.tok).reverse [] (stateStore states).reverse
      (acc ++ WSym.ssep :: tail) rsy.reverse [] (edgeStore A.edges).reverse st.reverse []) rfl
  simp only [wska_at_cand, wska_npre, wska_cand, List.reverse_reverse] at h3
  -- and the frame rebuilt, mark and all
  obtain ⟨w4, h4⟩ := xfer_cfg (src := WStk.kbk) (dst := WStk.cand) (self := WLbl.dv8)
    (cont := WLbl.dv9) (upd := fun w => { w with sym := none }) rfl (by decide)
    ((encNat m).map WSym.tok).reverse w3
    (wska [] ((encNat m).map WSym.tok).reverse [] (stateStore states).reverse
      (st ++ (acc ++ WSym.ssep :: tail)) rsy.reverse [] (edgeStore A.edges).reverse [] []) rfl
  simp only [wska_at_cand, wska_kbk, wska_cand, List.reverse_reverse] at h4
  have h5 := step_pushc (k := WStk.cand) (x := WSym.pmark) (L := WLbl.dv9) (L' := WLbl.dv10) rfl
    w4
    (wska [] [] [] (stateStore states).reverse
      ((encNat m).map WSym.tok ++ (st ++ (acc ++ WSym.ssep :: tail))) rsy.reverse []
      (edgeStore A.edges).reverse [] [])
  simp only [wska_at_cand, wska_cand] at h5
  obtain ⟨w6, h6⟩ := xfer_cfg (src := WStk.cbk) (dst := WStk.cand) (self := WLbl.dv10)
    (cont := WLbl.dv11) (upd := fun w => { w with sym := none }) rfl (by decide) rsy.reverse w4
    (wska [] [] [] (stateStore states).reverse
      (WSym.pmark :: ((encNat m).map WSym.tok ++ (st ++ (acc ++ WSym.ssep :: tail))))
      rsy.reverse [] (edgeStore A.edges).reverse [] []) rfl
  simp only [wska_at_cand, wska_cbk, wska_cand, List.reverse_reverse] at h6
  have h7 := step_pushc (k := WStk.cand) (x := WSym.ssep) (L := WLbl.dv11) (L' := WLbl.dv12) rfl
    w6
    (wska [] [] [] (stateStore states).reverse
      (rsy ++ WSym.pmark :: ((encNat m).map WSym.tok ++ (st ++ (acc ++ WSym.ssep :: tail)))) []
      [] (edgeStore A.edges).reverse [] [])
  simp only [wska_at_cand, wska_cand] at h7
  obtain ⟨w8, h8⟩ := xfer_cfg (src := WStk.obk) (dst := WStk.cand) (self := WLbl.dv12)
    (cont := WLbl.dv13) (upd := fun w => { w with sym := none }) rfl (by decide)
    (edgeStore A.edges).reverse w6
    (wska [] [] [] (stateStore states).reverse
      (WSym.ssep :: (rsy ++ WSym.pmark
        :: ((encNat m).map WSym.tok ++ (st ++ (acc ++ WSym.ssep :: tail))))) []
      [] (edgeStore A.edges).reverse [] []) rfl
  simp only [wska_at_cand, wska_obk, wska_cand, List.reverse_reverse] at h8
  have h9 := step_dv13 w8
    (wska [] [] [] (stateStore states).reverse
      (edgeStore A.edges ++ WSym.ssep :: (rsy ++ WSym.pmark
        :: ((encNat m).map WSym.tok ++ (st ++ (acc ++ WSym.ssep :: tail))))) [] [] [] [] [])
  simp only [wska_at_cand, wska_at_str, wska_cand, wska_str] at h9
  -- the declaration records back, and with them the identity accumulator
  obtain ⟨w10, h10⟩ := dv14_run (stateStore states).reverse
    (WSym.ssep :: (edgeStore A.edges ++ WSym.ssep :: (rsy ++ WSym.pmark
      :: ((encNat m).map WSym.tok ++ (st ++ (acc ++ WSym.ssep :: tail))))))
    [WSym.sep] w8 [] [] [] [] [] [] []
  rw [List.count_reverse, stateStore_count_sep, List.reverse_reverse, ← zeroStore_syms] at h10
  have c1 := RunsTo.trans (RunsTo.one h0) h1
  have c2 := RunsTo.trans c1 (RunsTo.trans h2 h3)
  have c3 := RunsTo.trans c2 (RunsTo.trans h4 (RunsTo.one h5))
  have c4 := RunsTo.trans c3 (RunsTo.trans h6 (RunsTo.one h7))
  have c5 := RunsTo.trans c4 (RunsTo.trans h8 (RunsTo.trans (RunsTo.one h9) h10))
  refine ⟨_, _, ?_, c5⟩
  have hm : ((encNat m).map WSym.tok).reverse.length = m + 1 := by
    simp only [List.length_reverse, List.length_map, encNat, List.length_append,
      List.length_replicate, List.length_singleton]
  have hsm : ((stateStore states).reverse).length = (stateStore states).length :=
    List.length_reverse ..
  have hrs : rsy.reverse.length = rsy.length := List.length_reverse ..
  have hsl : ((edgeStore A.edges).reverse).length = (edgeStore A.edges).length :=
    List.length_reverse ..
  have hst : st.reverse.length = st.length := List.length_reverse ..
  omega

/-- **The list spent**: the count's terminator read without a rule being touched, the records
last written prepended, the whole accumulator laid on the store stack, and the frame — the
declaration records, the frozen table, the count exhausted and the trailer — handed back. -/
theorem driverFinish_run (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (st acc tail : List WSym) (w : WSt) (hacc : ∀ x ∈ st ++ acc, x ≠ WSym.ssep) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ ruleListFinishBound (stateStore states).length (edgeStore A.edges).length
            (st ++ acc).length st.length ∧
      RunsTo wProgram j
        (wcfg .dv4 w (wska [] [] st (stateStore states).reverse
          ((encNat 0).map WSym.tok ++ (acc ++ WSym.ssep :: tail)) [] []
          (edgeStore A.edges).reverse [] []))
        (whlt w' (wska [] [] (st ++ acc) []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.ssep
            :: (WSym.tok Tok.s :: tail))) [] [] [] [] [])) := by
  have h0 := step_dv4_s w
    (wska [] [] st (stateStore states).reverse
      ((encNat 0).map WSym.tok ++ (acc ++ WSym.ssep :: tail)) [] []
      (edgeStore A.edges).reverse [] []) (acc ++ WSym.ssep :: tail)
    (by rw [wska_at_cand, encNat_zero_map, List.singleton_append])
  obtain ⟨w1, h1⟩ := moveNum_run (src := WStk.cand) (dst := WStk.kbk) (self := WLbl.df0)
    (cont := WLbl.df1) rfl (by decide) 0 (acc ++ WSym.ssep :: tail)
    { w with sym := some (WSym.tok Tok.s) }
    (wska [] [] st (stateStore states).reverse
      ((encNat 0).map WSym.tok ++ (acc ++ WSym.ssep :: tail)) [] []
      (edgeStore A.edges).reverse [] []) rfl
  simp only [wska_at_kbk, wska_cand, wska_kbk, List.append_nil, encNat_zero_map,
    List.reverse_cons, List.reverse_nil, List.nil_append] at h1
  obtain ⟨w2, h2⟩ := xfer_cfg (src := WStk.str) (dst := WStk.npre) (self := WLbl.df1)
    (cont := WLbl.df2) (upd := fun w => { w with sym := none }) rfl (by decide) st w1
    (wska [] [WSym.tok Tok.s] st (stateStore states).reverse (acc ++ WSym.ssep :: tail) [] []
      (edgeStore A.edges).reverse [] []) rfl
  simp only [wska_at_npre, wska_str, wska_npre, List.append_nil] at h2
  obtain ⟨w3, h3⟩ := xfer_cfg (src := WStk.npre) (dst := WStk.cand) (self := WLbl.df2)
    (cont := WLbl.df3) (upd := fun w => { w with sym := none }) rfl (by decide) st.reverse w2
    (wska [] [WSym.tok Tok.s] [] (stateStore states).reverse (acc ++ WSym.ssep :: tail) [] []
      (edgeStore A.edges).reverse st.reverse []) rfl
  simp only [wska_at_cand, wska_npre, wska_cand, List.reverse_reverse] at h3
  obtain ⟨w4, h4⟩ := scanStore_run (src := WStk.cand) (dst := WStk.npre) (self := WLbl.df3)
    (cont := WLbl.df4) rfl (by decide) (st ++ acc) hacc tail w3
    (wska [] [WSym.tok Tok.s] [] (stateStore states).reverse (st ++ (acc ++ WSym.ssep :: tail))
      [] [] (edgeStore A.edges).reverse [] [])
    (by rw [wska_at_cand, List.append_assoc])
  simp only [wska_at_npre, wska_cand, wska_npre, List.append_nil] at h4
  obtain ⟨w5, h5⟩ := xfer_cfg (src := WStk.npre) (dst := WStk.str) (self := WLbl.df4)
    (cont := WLbl.df5) (upd := fun w => { w with sym := none }) rfl (by decide)
    (st ++ acc).reverse w4
    (wska [] [WSym.tok Tok.s] [] (stateStore states).reverse tail [] []
      (edgeStore A.edges).reverse (st ++ acc).reverse []) rfl
  simp only [wska_at_str, wska_npre, wska_str, List.reverse_reverse, List.append_nil] at h5
  obtain ⟨w6, h6⟩ := xfer_cfg (src := WStk.kbk) (dst := WStk.cand) (self := WLbl.df5)
    (cont := WLbl.df6) (upd := fun w => { w with sym := none }) rfl (by decide)
    [WSym.tok Tok.s] w5
    (wska [] [WSym.tok Tok.s] (st ++ acc) (stateStore states).reverse tail [] []
      (edgeStore A.edges).reverse [] []) rfl
  simp only [wska_at_cand, wska_kbk, wska_cand, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append] at h6
  obtain ⟨w7, h7⟩ := xfer_cfg (src := WStk.cbk) (dst := WStk.cand) (self := WLbl.df6)
    (cont := WLbl.df7) (upd := fun w => { w with sym := none }) rfl (by decide) [] w6
    (wska [] [] (st ++ acc) (stateStore states).reverse (WSym.tok Tok.s :: tail) [] []
      (edgeStore A.edges).reverse [] []) rfl
  simp only [wska_at_cand, wska_cbk, wska_cand, List.reverse_nil, List.nil_append] at h7
  have h8 := step_pushc (k := WStk.cand) (x := WSym.ssep) (L := WLbl.df7) (L' := WLbl.df8) rfl
    w7
    (wska [] [] (st ++ acc) (stateStore states).reverse (WSym.tok Tok.s :: tail) [] []
      (edgeStore A.edges).reverse [] [])
  simp only [wska_at_cand, wska_cand] at h8
  obtain ⟨w9, h9⟩ := xfer_cfg (src := WStk.obk) (dst := WStk.cand) (self := WLbl.df8)
    (cont := WLbl.df9) (upd := fun w => { w with sym := none }) rfl (by decide)
    (edgeStore A.edges).reverse w7
    (wska [] [] (st ++ acc) (stateStore states).reverse
      (WSym.ssep :: WSym.tok Tok.s :: tail) [] [] (edgeStore A.edges).reverse [] []) rfl
  simp only [wska_at_cand, wska_obk, wska_cand, List.reverse_reverse] at h9
  have h10 := step_pushc (k := WStk.cand) (x := WSym.ssep) (L := WLbl.df9) (L' := WLbl.df10) rfl
    w9
    (wska [] [] (st ++ acc) (stateStore states).reverse
      (edgeStore A.edges ++ WSym.ssep :: WSym.tok Tok.s :: tail) [] [] [] [] [])
  simp only [wska_at_cand, wska_cand] at h10
  obtain ⟨w11, h11⟩ := xfer_cfg (src := WStk.sbk) (dst := WStk.cand) (self := WLbl.df10)
    (cont := WLbl.df11) (upd := fun w => { w with sym := none }) rfl (by decide)
    (stateStore states).reverse w9
    (wska [] [] (st ++ acc) (stateStore states).reverse
      (WSym.ssep :: (edgeStore A.edges ++ WSym.ssep :: WSym.tok Tok.s :: tail)) [] [] [] [] [])
    rfl
  simp only [wska_at_cand, wska_sbk, wska_cand, List.reverse_reverse] at h11
  have h12 := step_hlt (L := WLbl.df11) rfl w11
    (wska [] [] (st ++ acc) []
      (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.ssep
        :: WSym.tok Tok.s :: tail)) [] [] [] [] [])
  have c1 := RunsTo.trans (RunsTo.one h0) (RunsTo.trans h1 h2)
  have c2 := RunsTo.trans c1 (RunsTo.trans h3 h4)
  have c3 := RunsTo.trans c2 (RunsTo.trans h5 h6)
  have c4 := RunsTo.trans c3 (RunsTo.trans h7 (RunsTo.one h8))
  have c5 := RunsTo.trans c4 (RunsTo.trans h9 (RunsTo.one h10))
  have c6 := RunsTo.trans c5 (RunsTo.trans h11 (RunsTo.one h12))
  refine ⟨_, _, ?_, c6⟩
  have hsm : ((stateStore states).reverse).length = (stateStore states).length :=
    List.length_reverse ..
  have hsl : ((edgeStore A.edges).reverse).length = (edgeStore A.edges).length :=
    List.length_reverse ..
  have hst : st.reverse.length = st.length := List.length_reverse ..
  have hac : (st ++ acc).reverse.length = (st ++ acc).length := List.length_reverse ..
  have h1s : ([WSym.tok Tok.s] : List WSym).length = 1 := rfl
  have h0s : ([] : List WSym).length = 0 := rfl
  simp only [ruleListFinishBound]
  omega

end Silmaril.Proofs.Computability.Pds.Store

end
