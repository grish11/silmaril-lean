module

public import Silmaril.Computability.Pds.Table.Defs
public import Silmaril.Proofs.Computability.Pds.Integrate

@[expose] public section

namespace Silmaril.Proofs.Computability.Pds.Table

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Stage
open Silmaril.Computability.Pds.Grammar
open Silmaril.Computability.Pds.Work
open Silmaril.Computability.Pds.Table
open Silmaril.Proofs.Computability.Pds.Grammar (upd_inp upd_ctr ctr_eq_self numCtr_run)
open Turing

/-! ## The machine reads the query

Only the finish and the reserved `val` labels differ from `queryProgram`, so the decoder —
including the site-indexed copy of the first three fields a round re-runs — is inherited. -/

theorem readsQuery_tab : ReadsQuery tabProgram := by
  intro l hl
  cases l with
  | num i p => rfl
  | tag i p => rfl
  | lst i p => rfl
  | done => simp [ctrlLbl] at hl
  | val v => simp [ctrlLbl] at hl

/-! ## The round traversal's fields are valid -/

theorem fRState_valid : Valid tabProgram fRState :=
  fStateAt_valid readsQuery_tab .rst .rsn rfl

theorem fRStates_valid : Valid tabProgram fRStates :=
  fListAt_valid readsQuery_tab .rstates _ fRState_valid rfl rfl (by decide)

theorem fRLetters_valid : Valid tabProgram fRLetters :=
  fListAt_valid readsQuery_tab .rletters _ (fNumAt_valid readsQuery_tab .rle) rfl rfl
    (by decide)

theorem fRTarget_valid : Valid tabProgram fRTarget :=
  prodF_valid (fNumAt .rlc) (fNumAt_valid readsQuery_tab .rlc) _
    (fListAt_valid readsQuery_tab .rpush _ (fNumAt_valid readsQuery_tab .rpu) rfl rfl
      (by decide)) rfl

theorem fRTargets_valid : Valid tabProgram fRTargets :=
  fListAt_valid readsQuery_tab .rtargets _ fRTarget_valid rfl rfl (by decide)

/-- **A skipped rule is read by the compiled rule field**, whose exit is the subject list's
loop — so skipping an item costs the loop step, the dispatch step and the field. -/
theorem fRRule_valid : Valid tabProgram fRRule :=
  prodF_valid (fNumAt .rrs) (fNumAt_valid readsQuery_tab .rrs) _
    (prodF_valid (fNumAt .rrp) (fNumAt_valid readsQuery_tab .rrp) _ fRTargets_valid rfl) rfl

/-- The round's rule field reads exactly what the decoder's does. -/
theorem fRRule_spec : fRRule.spec = fQRule.spec := rfl

/-- And encodes exactly what the decoder's does. -/
theorem fRRule_enc : fRRule.enc = fQRule.enc := rfl

/-- The round's states field reads exactly what the decoder's does. -/
theorem fRStates_spec : fRStates.spec = fQStates.spec := rfl

/-- The round's letters field reads exactly what the decoder's does. -/
theorem fRLetters_spec : fRLetters.spec = fQLetters.spec := rfl

/-! ## The sites -/

theorem tabScan_ok : ScanOk tabProgram tabScan where
  hloop := rfl
  hit1 := rfl
  hit2 := rfl
  hin1 := rfl
  hin2 := rfl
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

theorem tabSite_ok : TblOk tabProgram tabSite where
  hpark := rfl
  hrst2 := rfl
  htl1 := rfl
  htl2 := rfl
  hscan := tabScan_ok
  hfin := rfl

/-! ## The two new statements, one transition each -/

section Steps

variable {Λ : Type} {M : Λ → TM2.Stmt alph Λ St}

theorem step_push (L cont : Λ) {d : Ctr} (hL : M L = pushStmt d cont) (s : St)
    (bs o : List Bool) (cs : Ctr → List Unit) :
    TM2.step M (cfg s L bs o cs)
      = some (cfg s cont bs o (Function.update cs d (() :: cs d))) := by
  show some (TM2.stepAux (M L) s (stks bs o cs)) = _
  rw [hL, pushStmt]
  show some (TM2.Cfg.mk (some cont) s
      (Function.update (stks bs o cs) (Stk.ctr d) (() :: cs d))) = _
  rw [upd_ctr]
  rfl

theorem step_flagCont_cons (L cont : Λ) (hL : M L = flagContStmt cont) (s : St)
    (bs o : List Bool) (cs : Ctr → List Unit) (u : List Unit) (h : cs .flag = () :: u) :
    TM2.step M (cfg s L bs o cs)
      = some (cfg .start cont bs o (Function.update cs .flag u)) := by
  have hcs : stks bs o cs (Stk.ctr Ctr.flag) = () :: u := h
  show some (TM2.stepAux (M L) s (stks bs o cs)) = _
  rw [hL, flagContStmt]
  simp only [TM2.stepAux, hcs, List.head?_cons, List.tail_cons]
  rw [upd_ctr]
  rfl

theorem step_flagCont_nil (L cont : Λ) (hL : M L = flagContStmt cont) (s : St)
    (bs o : List Bool) (cs : Ctr → List Unit) (h : cs .flag = []) :
    TM2.step M (cfg s L bs o cs) = some (hlt .reject bs o cs) := by
  have hcs : stks bs o cs (Stk.ctr Ctr.flag) = [] := h
  show some (TM2.stepAux (M L) s (stks bs o cs)) = _
  rw [hL, flagContStmt]
  simp only [TM2.stepAux, hcs, List.head?_nil, List.tail_nil]
  rw [upd_ctr, ctr_eq_self cs .flag h]
  rfl

theorem step_accept (L : Λ) (hL : M L = acceptStmt) (s : St) (bs o : List Bool)
    (cs : Ctr → List Unit) :
    TM2.step M (cfg s L bs o cs) = some (hlt .accept bs o cs) := by
  show some (TM2.stepAux (M L) s (stks bs o cs)) = _
  rw [hL, acceptStmt]
  rfl

end Steps

/-! ## The operation: a bounded table scan, callable from a field loop

From anywhere in a traversal, with the key tallied, the machine parks the rest of the
encoding, restores it, scans the declared-states table and returns to the continuation with
the key preserved, the encoding intact and every other counter untouched. -/

section Operation

variable {Λ : Type} {M : Λ → TM2.Stmt alph Λ St} {base : Ctr → List Unit}

/-- **The table scan, as an operation.** The table is the encoding's first field — a
length-prefixed list of serialized states — and `o.reverse ++ inp = bs` says only that the
traversal's cursor is somewhere in that encoding. -/
theorem table_scan_run (site : TblSite Λ) (hs : TblOk M site) (k : Nat ⊕ Nat)
    (ss : List (Nat ⊕ Nat)) (bs r1 inp o : List Bool)
    (hdec : bs = encNum ss.length ++ (elemsBitsOf ss ++ r1))
    (hsplit : o.reverse ++ inp = bs) (fl : Nat) :
    ∃ (j : Nat), j ≤ 5 * bs.length + 5 + scanBound (idxOf k) ss ∧
      RunsTo M j (cfg .start site.park inp o (wkey base k fl 0))
        (cfg .start site.cont [] bs.reverse (wkey base k (fl + countMatches k ss) 0)) := by
  -- park what is left of the input
  have hpark := Silmaril.Proofs.Computability.Pds.Work.shift_run (M := M) hs.hpark inp .start o
    (wkey base k fl 0)
  -- restore the whole encoding
  have hrev : (inp.reverse ++ o).reverse = bs := by
    rw [List.reverse_append, List.reverse_reverse, hsplit]
  have hrst : RunsTo M ((inp.reverse ++ o).length + 1)
      (cfg .start site.rst2 [] (inp.reverse ++ o) (wkey base k fl 0))
      (cfg .start site.tl1 bs [] (wkey base k fl 0)) := by
    have h := Silmaril.Proofs.Computability.Pds.Work.restore_run (M := M) hs.hrst2 (inp.reverse ++ o) .start [] (wkey base k fl 0)
    rw [List.append_nil, hrev] at h
    exact h
  -- the table's length prefix
  have hpref : RunsTo M (2 * ss.length + 2)
      (cfg .start site.tl1 bs [] (wkey base k fl 0))
      (cfg .start site.scan.sloop (elemsBitsOf ss ++ r1) ((encNum ss.length).reverse ++ [])
        (wkey base k fl ss.length)) := by
    rw [hdec, Silmaril.Proofs.Computability.Pds.Work.wkey_eq,
      Silmaril.Proofs.Computability.Pds.Work.wkey_eq]
    have h := numCtr_run (M := M)
      (L1 := site.tl1) (L2 := site.tl2) (cont := site.scan.sloop) (d := Ctr.c0)
      hs.htl1 hs.htl2 ss.length (elemsBitsOf ss ++ r1) []
      (wst base (idxOf k) (tagOf k) 0 0 0 0 0 0 fl 0)
    have hc : (wst base (idxOf k) (tagOf k) 0 0 0 0 0 0 fl 0) Ctr.c0 = ([] : List Unit) := rfl
    rw [hc, show List.replicate ss.length () ++ ([] : List Unit)
      = List.replicate ss.length () from List.append_nil _,
      Silmaril.Proofs.Computability.Pds.Work.wst_c0] at h
    exact h
  -- the scan
  obtain ⟨j3, hj3, hscan⟩ := Silmaril.Proofs.Computability.Pds.Work.scan_run_at (base := base) site.scan hs.hscan k ss r1
    ((encNum ss.length).reverse ++ []) fl
  -- park what the scan left unread
  have hfin : RunsTo M (r1.length + 1)
      (cfg .start site.scan.fin r1
        ((elemsBitsOf ss).reverse ++ ((encNum ss.length).reverse ++ []))
        (wkey base k (fl + countMatches k ss) 0))
      (cfg .start site.cont [] bs.reverse (wkey base k (fl + countMatches k ss) 0)) := by
    have h := Silmaril.Proofs.Computability.Pds.Work.shift_run (M := M) hs.hfin r1 .start
      ((elemsBitsOf ss).reverse ++ ((encNum ss.length).reverse ++ []))
      (wkey base k (fl + countMatches k ss) 0)
    have hout : r1.reverse ++ ((elemsBitsOf ss).reverse ++ ((encNum ss.length).reverse ++ []))
        = bs.reverse := by
      rw [hdec]
      simp only [List.reverse_append, List.append_assoc, List.append_nil]
    rw [hout] at h
    exact h
  refine ⟨inp.length + 1 + ((inp.reverse ++ o).length + 1) + (2 * ss.length + 2) + j3 +
    (r1.length + 1), ?_, ?_⟩
  · have h1 : inp.length ≤ bs.length := by
      rw [← hsplit, List.length_append]
      omega
    have h2 : (inp.reverse ++ o).length = bs.length := by
      rw [← hsplit]
      simp only [List.length_append, List.length_reverse]
      omega
    have h3 : r1.length ≤ bs.length := by
      rw [hdec]
      simp only [List.length_append]
      omega
    have h4 : ss.length ≤ bs.length := by
      have h5 := Silmaril.Proofs.Computability.Pds.Work.length_le_elemsBits ss
      rw [hdec]
      simp only [List.length_append]
      omega
    omega
  · exact RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans hpark hrst) hpref) hscan) hfin

end Operation

end Silmaril.Proofs.Computability.Pds.Table
