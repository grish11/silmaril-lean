module

public import Silmaril.Computability.Pds.Clause.Defs
public import Silmaril.Proofs.Computability.Pds.Table

@[expose] public section

namespace Silmaril.Proofs.Computability.Pds.Clause

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Stage
open Silmaril.Computability.Pds.Grammar
open Silmaril.Computability.Pds.Work
open Silmaril.Computability.Pds.Table
open Silmaril.Computability.Pds.Clause
open Silmaril.Proofs.Computability.Pds.Grammar (upd_inp upd_ctr ctr_eq_self numCtr_run)
open Silmaril.Proofs.Computability.Pds.Table (loc_c0 loc_c0_val loc_key loc_skip loc_skip_val
  loc_idx loc_idx_val loc_bk3 loc_noCtr)
open Turing

/-! ## The machine reads the query

Only the finish and the reserved `sw` labels differ from `queryProgram`, so every field of the
decoder — and of the traversals the sweeps re-run — is the compiler's own. -/

theorem readsQuery_cl : ReadsQuery clProgram := by
  intro l hl
  cases l with
  | num i p => rfl
  | tag i p => rfl
  | lst i p => rfl
  | done => simp [ctrlLbl] at hl
  | val v => simp [ctrlLbl] at hl
  | sw s v => simp [ctrlLbl] at hl

/-! ## The traversals' fields are valid -/

theorem fState_valid (s : Sweep) : Valid clProgram (fState s) :=
  fStateAt_valid readsQuery_cl (.st' s .st) (.sn' s .sn) rfl

theorem fStates_valid (s : Sweep) : Valid clProgram (fStates s) :=
  fListAt_valid readsQuery_cl (.ls' s .states) _ (fState_valid s) rfl rfl rfl

theorem fLetters_valid (s : Sweep) : Valid clProgram (fLetters s) :=
  fListAt_valid readsQuery_cl (.ls' s .letters) _ (fNumAt_valid readsQuery_cl (.sn' s .le))
    rfl rfl rfl

theorem fPush_valid (s : Sweep) : Valid clProgram (fPush s) :=
  fListAt_valid readsQuery_cl (.ls' s .push) _ (fNumAt_valid readsQuery_cl (.sn' s .pu))
    rfl rfl rfl

theorem fTarget_valid (s : Sweep) : Valid clProgram (fTarget s) :=
  prodF_valid (fNumAt (.sn' s .lc)) (fNumAt_valid readsQuery_cl (.sn' s .lc)) _
    (fPush_valid s) rfl

/-- The targets list is a compiled field on the first two sweeps; on the third its loop
**dispatches**, which is how a target becomes the item a round checks. -/
theorem fTargets_valid (s : Sweep) (hs : s ≠ .s3) : Valid clProgram (fTargets s) := by
  refine fListAt_valid readsQuery_cl (.ls' s .targets) _ (fTarget_valid s) ?_ rfl ?_
  · cases s with
    | s1 => rfl
    | s2 => rfl
    | s3 => exact absurd rfl hs
  · cases s with
    | s1 => rfl
    | s2 => rfl
    | s3 => exact absurd rfl hs

theorem fRule_valid (s : Sweep) (hs : s ≠ .s3) : Valid clProgram (fRule s) :=
  prodF_valid (fNumAt (.sn' s .rs)) (fNumAt_valid readsQuery_cl (.sn' s .rs)) _
    (prodF_valid (fNumAt (.sn' s .rp)) (fNumAt_valid readsQuery_cl (.sn' s .rp)) _
      (fTargets_valid s hs) rfl) rfl

theorem fPState_valid (s : Sweep) : Valid clProgram (fPState s) :=
  fStateAt_valid readsQuery_cl (.st' s .pst) (.sn' s .psn) rfl

theorem fPStates_valid (s : Sweep) : Valid clProgram (fPStates s) :=
  fListAt_valid readsQuery_cl (.ls' s .pstates) _ (fPState_valid s) rfl rfl rfl

/-- The traversals read exactly what the decoder's own fields do. -/
theorem fRule_spec (s : Sweep) : (fRule s).spec = fQRule.spec := rfl

/-- And encode what they do. -/
theorem fRule_enc (s : Sweep) : (fRule s).enc = fQRule.enc := rfl

theorem fStates_spec (s : Sweep) : (fStates s).spec = fQStates.spec := rfl

theorem fLetters_spec (s : Sweep) : (fLetters s).spec = fQLetters.spec := rfl

theorem fPStates_spec (s : Sweep) : (fPStates s).spec = fQStates.spec := rfl

/-! ## The scans and the sweeps' bookkeeping -/

theorem cmpState_ok (s : Sweep) (hs : s ≠ .s2) : CmpOk clProgram (cmpState s) where
  hloop := by
    cases s with
    | s1 => rfl
    | s2 => exact absurd rfl hs
    | s3 => rfl
  hdupK := by cases s <;> rfl
  hdupKT := by cases s <;> rfl
  hrstK := by cases s <;> rfl
  hrstKT := by cases s <;> rfl
  heqI := by cases s <;> rfl
  heqT := by cases s <;> rfl
  hsetF := by cases s <;> rfl
  hclrI := by cases s <;> rfl
  hclrA := by cases s <;> rfl
  hclrIT := by cases s <;> rfl
  hclrAT := by cases s <;> rfl

theorem cmpNum_ok : CmpOk clProgram (cmpNum .s2) where
  hloop := rfl
  hdupK := rfl
  hdupKT := rfl
  hrstK := rfl
  hrstKT := rfl
  heqI := rfl
  heqT := rfl
  hsetF := rfl
  hclrI := rfl
  hclrA := rfl
  hclrIT := rfl
  hclrAT := rfl

/-- The declared-states table, for a sweep that scans it. -/
theorem tblStates_ok (s : Sweep) (hs : s ≠ .s2) :
    TblGenOk clProgram (tblStates s) encStateB (fun x => 2 * idxOf x + 4) idxOf tagOf where
  hpark := by cases s <;> rfl
  hrst2 := by
    cases s with
    | s1 => rfl
    | s2 => exact absurd rfl hs
    | s3 => rfl
  htl1 := by cases s <;> rfl
  htl2 := by cases s <;> rfl
  hcmp := cmpState_ok s hs
  hitem := by
    cases s with
    | s1 => exact Work.itemOk_stateAt (M := clProgram) rfl rfl rfl rfl
    | s2 => exact absurd rfl hs
    | s3 => exact Work.itemOk_stateAt (M := clProgram) rfl rfl rfl rfl
  hfin := by cases s <;> rfl

/-- The alphabet table, with the states field as its prelude. -/
theorem tblLetters_ok :
    TblGenOk clProgram tblLetters encNum (fun n => 2 * n + 2) id (fun _ => 0) where
  hpark := rfl
  hrst2 := rfl
  htl1 := rfl
  htl2 := rfl
  hcmp := cmpNum_ok
  hitem := Work.itemOk_num (M := clProgram) rfl rfl
  hfin := rfl

theorem sw1_ok : SwOk clProgram sw1 where
  hcont := rfl
  hrvd := rfl
  hclrF := rfl
  hclrK := rfl
  hinc := rfl
  hrstA := rfl
  hdupI := rfl
  hcpI := rfl
  hexh := rfl
  hxclr := rfl
  hxrst := rfl

theorem sw2_ok : SwOk clProgram sw2 where
  hcont := rfl
  hrvd := rfl
  hclrF := rfl
  hclrK := rfl
  hinc := rfl
  hrstA := rfl
  hdupI := rfl
  hcpI := rfl
  hexh := rfl
  hxclr := rfl
  hxrst := rfl

theorem sw3_ok : SwOk clProgram sw3 where
  hcont := rfl
  hrvd := rfl
  hclrF := rfl
  hclrK := rfl
  hinc := rfl
  hrstA := rfl
  hdupI := rfl
  hcpI := rfl
  hexh := rfl
  hxclr := rfl
  hxrst := rfl

/-! ## The counters the traversals need clear -/

theorem loc_uses_states (s : Sweep) (i sk bk key : Nat) (d : Ctr)
    (hd : (fStates s).uses d = true) : loc i sk bk 0 key d = [] := by
  revert hd
  cases d <;>
    simp [loc, locT, wst, rsts, Clause.fStates, Clause.fState, fListAt, fStateAt, fNumAt, tagF, listF,
      unaryF, usesOr, usesAdd, usesNone, lstCtr]

theorem loc_uses_letters (s : Sweep) (i sk bk key : Nat) (d : Ctr)
    (hd : (fLetters s).uses d = true) : loc i sk bk 0 key d = [] := by
  revert hd
  cases d <;>
    simp [loc, locT, wst, rsts, Clause.fLetters, fListAt, fNumAt, listF, unaryF, usesAdd, usesNone,
      lstCtr]

theorem loc_uses_pstates (s : Sweep) (i sk bk key : Nat) (d : Ctr)
    (hd : (fPStates s).uses d = true) : loc i sk bk 0 key d = [] := by
  revert hd
  cases d <;>
    simp [loc, locT, wst, rsts, Clause.fPStates, Clause.fPState, fListAt, fStateAt, fNumAt, tagF, listF,
      unaryF, usesOr, usesAdd, usesNone, lstCtr]

theorem loc_uses_rule (s : Sweep) (i sk bk rem key : Nat) (d : Ctr)
    (hd : (fRule s).uses d = true) : loc i sk bk rem key d = [] := by
  revert hd
  cases d <;>
    simp [loc, locT, wst, rsts, Clause.fRule, Clause.fTargets, Clause.fTarget, Clause.fPush, fListAt, fNumAt, prodF, listF,
      unaryF, usesOr, usesAdd, usesNone, lstCtr]

theorem loc_uses_target (s : Sweep) (i sk bk rem key : Nat) (d : Ctr)
    (hd : (fTarget s).uses d = true) : loc i sk bk rem key d = [] := by
  revert hd
  cases d <;>
    simp [loc, locT, wst, rsts, Clause.fTarget, Clause.fPush, fListAt, fNumAt, prodF, listF, unaryF, usesOr,
      usesAdd, usesNone, lstCtr]

/-! ## A sweep's traversal prefix

The declared states and letters are re-read with the compiler's own fields and the rule count
is loaded, so the subject list's loop is entered with the rules on the input stack. -/

theorem clPassA (s : Sweep) {bs : List Bool} {t : QueryTuple} {rest : List Bool}
    (h : specQuery bs = some (t, rest)) (i sk : Nat) (o : List Bool) :
    ∃ (j : Nat) (c x y : List Bool),
      j ≤ 4 * bs.length + 2 ∧ bs = c ++ x ∧ t.2.2.1.length ≤ bs.length ∧
      x = t.2.2.1.flatMap (fRule s).enc ++ y ∧
      RunsTo clProgram j
        (cfg .start (QLbl.lst (.ls' s .states) LPos.l1) bs o (loc i sk 0 0 0))
        (cfg .start (QLbl.lst (.ls' s .rules) LPos.loop) x (c.reverse ++ o)
          (loc i sk 0 t.2.2.1.length 0)) := by
  obtain ⟨b1, b2, b3, hs1, hs2, hs3⟩ := Table.query_fields h
  have hsound1 : bs = (fStates s).enc t.1 ++ b1 := (fStates_valid s).sound t.1 bs b1 hs1
  have hsound2 : b1 = (fLetters s).enc t.2.1 ++ b2 := (fLetters_valid s).sound t.2.1 b1 b2 hs2
  have hr1 := (fStates_valid s).run t.1 bs b1 o (loc i sk 0 0 0) hs1
    (fun d hd => loc_uses_states s i sk 0 0 d hd)
  have hr2 := (fLetters_valid s).run t.2.1 b1 b2 (((fStates s).enc t.1).reverse ++ o)
    (loc i sk 0 0 0) hs2 (fun d hd => loc_uses_letters s i sk 0 0 d hd)
  rw [show fQRules.spec = decListB fQRule.spec from rfl, decListB] at hs3
  cases hn : Stage.decNatBits b2 with
  | none => simp [hn] at hs3
  | some v =>
    simp only [hn] at hs3
    have hlen : t.2.2.1.length = v.1 :=
      Silmaril.Proofs.Computability.Pds.Grammar.decCountB_length fQRule.spec v.1 v.2 _ _ hs3
    have hb2 : b2 = encNum v.1 ++ v.2 := Grammar.specNum_sound b2 v.1 v.2 hn
    have hflat : v.2 = t.2.2.1.flatMap (fRule s).enc ++ b3 := by
      have h' := Silmaril.Proofs.Computability.Pds.Grammar.decCountB_sound fQRule.spec
        fQRule.enc (fun a bs' rest' hh => (fQRule_valid).sound a bs' rest' hh) v.1 v.2
        t.2.2.1 b3 hs3
      exact h'
    have hpref : RunsTo clProgram (2 * v.1 + 2)
        (cfg .start (QLbl.lst (.ls' s .rules) LPos.l1) b2
          (((fLetters s).enc t.2.1).reverse ++ (((fStates s).enc t.1).reverse ++ o))
          (loc i sk 0 0 0))
        (cfg .start (QLbl.lst (.ls' s .rules) LPos.loop) v.2
          ((encNum v.1).reverse ++
            (((fLetters s).enc t.2.1).reverse ++ (((fStates s).enc t.1).reverse ++ o)))
          (loc i sk 0 v.1 0)) := by
      rw [hb2]
      have h' := numCtr_run (M := clProgram) (L1 := QLbl.lst (.ls' s .rules) LPos.l1)
        (L2 := QLbl.lst (.ls' s .rules) LPos.l2)
        (cont := QLbl.lst (.ls' s .rules) LPos.loop) (d := Ctr.c0) rfl (by cases s <;> rfl) v.1
        v.2 (((fLetters s).enc t.2.1).reverse ++ (((fStates s).enc t.1).reverse ++ o))
        (loc i sk 0 0 0)
      have hc : loc i sk 0 0 0 Ctr.c0 = ([] : List Unit) := rfl
      rw [hc, show List.replicate v.1 () ++ ([] : List Unit)
        = List.replicate v.1 () from List.append_nil _, loc_c0] at h'
      exact h'
    refine ⟨(fStates s).cost t.1 + (fLetters s).cost t.2.1 + (2 * v.1 + 2),
      (fStates s).enc t.1 ++ ((fLetters s).enc t.2.1 ++ encNum v.1), v.2, b3, ?_, ?_, ?_, ?_, ?_⟩
    · have hc1 : (fStates s).cost t.1 ≤ 2 * ((fStates s).enc t.1).length :=
        (fStates_valid s).cost_le t.1
      have hc2 : (fLetters s).cost t.2.1 ≤ 2 * ((fLetters s).enc t.2.1).length :=
        (fLetters_valid s).cost_le t.2.1
      have hl1 : bs.length = ((fStates s).enc t.1).length + b1.length := by
        rw [hsound1, List.length_append]
      have hl2 : b1.length = ((fLetters s).enc t.2.1).length + b2.length := by
        rw [hsound2, List.length_append]
      have hl3 : b2.length = 2 * v.1 + 2 + v.2.length := by
        rw [hb2, List.length_append, Grammar.length_encNum]
      omega
    · rw [hsound1, hsound2, hb2]
      simp only [List.append_assoc]
    · have hl1 : bs.length = ((fStates s).enc t.1).length + b1.length := by
        rw [hsound1, List.length_append]
      have hl2 : b1.length = ((fLetters s).enc t.2.1).length + b2.length := by
        rw [hsound2, List.length_append]
      have hl3 : b2.length = 2 * v.1 + 2 + v.2.length := by
        rw [hb2, List.length_append, Grammar.length_encNum]
      omega
    · exact hflat
    · rw [hlen]
      have hchain := RunsTo.trans (RunsTo.trans hr1 hr2) hpref
      have hout : (encNum v.1).reverse ++
          (((fLetters s).enc t.2.1).reverse ++ (((fStates s).enc t.1).reverse ++ o))
          = ((fStates s).enc t.1 ++ ((fLetters s).enc t.2.1 ++ encNum v.1)).reverse ++ o := by
        simp only [List.reverse_append, List.append_assoc]
      rw [hout] at hchain
      exact hchain

end Silmaril.Proofs.Computability.Pds.Clause
