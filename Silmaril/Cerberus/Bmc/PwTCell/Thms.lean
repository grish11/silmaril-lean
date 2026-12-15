module

public import Silmaril.Cerberus.Bmc.PwTCell.Defs
public import Silmaril.Machine.PwTTrace.Thms
import Silmaril.Proofs.Cerberus.Bmc.PwTCell.Result
import Silmaril.Proofs.Cerberus.Bmc.PwTCell.Check

public section

namespace Silmaril.Cerberus.Bmc.PwTCell

open Semantics.PwT Machine.PwTTrace

/-! ## Denotation, observation and execution -/

theorem result_denotes (v r : Byte) : Denotes thread (program v) (result v r) :=
  Proofs.Cerberus.Bmc.PwTCell.result_denotes v r

/-- The store makes the load precondition tautological whatever the load label. -/
theorem result_complete (v r : Byte) : (result v r).Complete :=
  Proofs.Cerberus.Bmc.PwTCell.result_complete v r

/-- Assigning the initial cell value does not constrain the returned label. -/
theorem joint_at (i v r : Byte) :
    let P := result v r
    ∃ w : World, w.loc cell = i.val ∧ w.ereg 1 = r.val ∧ P.Agrees w ∧ P.termination.Holds w ∧
      ∀ e ∈ P.events, (P.pre e).Holds w :=
  Proofs.Cerberus.Bmc.PwTCell.joint_at i v r

theorem schedule_result_iff (v r : Byte) (xs : List Action) :
    Schedule (result v r) xs ↔ xs = word v r :=
  Proofs.Cerberus.Bmc.PwTCell.schedule_result_iff v r xs

theorem observes_result_iff {O : Type*} (emit : Action → List O) (out : List O) (v r : Byte) :
    Observes (result v r) emit out ↔ (word v r).flatMap emit = out := by
  have h := result_complete v r
  simp [Observes, h.wf, joint_of_complete h, schedule_result_iff]

theorem memory_iff (i v r t : Byte) :
    memory.MTr i (word v r) t ↔ r = v ∧ t = v :=
  Proofs.Cerberus.Bmc.PwTCell.memory_iff i v r t

theorem realizes_result_iff {O : Type*} (emit : Action → List O) (out : List O)
    (i v r t : Byte) :
    Realizes (result v r) memory id emit i out t ↔
      r = v ∧ t = v ∧ (word v r).flatMap emit = out :=
  Proofs.Cerberus.Bmc.PwTCell.realizes_result_iff emit out i v r t

/-! ## Candidate identity and policy -/

theorem ids_unique : Preexec.idsUnique pre := by unfold Preexec.idsUnique; decide

theorem initial_hidden (i v r : Byte) (k : Fin 3) :
    let η := (candidate i v r k).envForRC11 pre () false
    η.active (0 : Fin 3) = true ∧ η.visible (0 : Fin 3) = false := ⟨rfl, rfl⟩

theorem readout_eq (i v r : Byte) (k : Fin 3) :
    readout i v r k = some [(0, store v), (1, load r)] := rfl

theorem readout_named (i v r : Byte) (k : Fin 3) :
    readout i v r k = some ((result v r).events.map (fun e => (e, (result v r).label e))) := rfl

theorem dep_iff_po (v r : Byte) (d e : Nat) :
    (result v r).dep d e ↔ Preexec.Raw pre.po d e := by
  simp only [result, buildSeq_dep]
  change (d ∈ [0, 1] ∧ e ∈ [0, 1] ∧ d < e) ↔ (d, e) ∈ [(0, 1)]
  simp; omega

theorem witness_iff (i v r : Byte) (k : Fin 3) :
    BaseWitness.checkPreexec pre () (candidate i v r k).witness = true ↔
      (k = 0 ∧ r = i) ∨ (k = 1 ∧ r = v) :=
  Proofs.Cerberus.Bmc.PwTCell.witness_iff i v r k

/-- Classification by the pinned CAT program, including the UB check. -/
theorem verdict_eq (i v r : Byte) (k : Fin 3) :
    verdict i v r k =
      if k = 1 ∧ r = v then some .accepted
      else if k = 0 ∧ r = i then some .inconsistent
      else some .witnessRejected :=
  Proofs.Cerberus.Bmc.PwTCell.verdict_eq i v r k

theorem accepted_iff (i v r : Byte) (k : Fin 3) :
    verdict i v r k = some .accepted ↔ k = 1 ∧ r = v := by
  rw [verdict_eq]
  grind

/-- Exact comparison for this fixed carrier and result. The scalar final
state is derived on the machine side. CAT supplies a classification. -/
theorem accepted_readout_iff {O : Type*} (emit : Action → List O) (out : List O) (i v r : Byte) :
    (∃ k rows, verdict i v r k = some .accepted ∧ readout i v r k = some rows ∧
      rows.flatMap (fun row => emit row.2) = out) ↔
      Realizes (result v r) memory id emit i out v := by
  simp [accepted_iff, readout_eq, realizes_result_iff, word, and_assoc]

/-- Even a complete denoted trace with a passing base witness can fail
every RF choice under the bounded RC11 policy. -/
theorem stale_read :
    StmtObserves thread (program 1) (fun a => [a]) (word 1 0) ∧
    BaseWitness.checkPreexec pre () (candidate 0 1 0 0).witness = true ∧
    (∀ k, verdict 0 1 0 k ≠ some .accepted) ∧
    (∀ t, ¬ memory.MTr 0 (word 1 0) t) := by
  refine ⟨⟨result 1 0, result_denotes .., (observes_result_iff ..).mpr rfl⟩, rfl, ?_, ?_⟩
  · simp [accepted_iff]
  · simp [memory_iff]

end Silmaril.Cerberus.Bmc.PwTCell
