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

end Silmaril.Proofs.Computability.Pds.Clause
