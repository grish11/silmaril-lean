module

public import Silmaril.Cerberus.Bmc.PwTCell.Defs
public import Silmaril.Cerberus.Bmc.ConcreteRC11.Thms

public section

namespace Silmaril.Proofs.Cerberus.Bmc.PwTCell

open Silmaril.Cerberus.Bmc PwTCell ConcreteRC11

private theorem sources (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by omega

theorem witness_iff (i v r : Byte) (k : Fin 3) :
    BaseWitness.checkPreexec pre () (candidate i v r k).witness = true ↔
      (k = 0 ∧ r = i) ∨ (k = 1 ∧ r = v) := by
  rcases sources k with rfl | rfl | rfl
  · change ((r == i) && true && true && true && true) = true ↔ _
    simp
  · change ((r == v) && true && true && true && true) = true ↔ _
    simp
  · change false = true ↔ _
    simp

/-- After the value check, the CAT inputs depend only on the RF selector. -/
private theorem checked_verdict (i v r : Byte) (k : Fin 3)
    (h : BaseWitness.checkPreexec pre () (candidate i v r k).witness = true) :
    verdict i v r k = verdict 0 0 0 k := by
  have h0 : BaseWitness.checkPreexec pre () (candidate 0 0 0 k).witness = true := by
    rw [witness_iff] at h ⊢
    rcases h with ⟨hk, _⟩ | ⟨hk, _⟩ <;> simp [hk]
  unfold verdict
  rw [run_of_checks pre () _ false rfl h, run_of_checks pre () _ false rfl h0]
  rfl

private theorem initial_verdict : verdict 0 0 0 0 = some .inconsistent := by decide +kernel

private theorem store_verdict : verdict 0 0 0 1 = some .accepted := by decide +kernel

private theorem rejected (c : Candidate (Preexec.ids pre).length)
    (hp : c.checkPartition pre = true) (hw : BaseWitness.checkPreexec pre () c.witness = false) :
    run pre () c false = .ok .witnessRejected := by
  simp [run, runWith, hp, hw]
  rfl

theorem verdict_eq (i v r : Byte) (k : Fin 3) :
    verdict i v r k =
      if k = 1 ∧ r = v then some .accepted
      else if k = 0 ∧ r = i then some .inconsistent
      else some .witnessRejected := by
  by_cases h : BaseWitness.checkPreexec pre () (candidate i v r k).witness = true
  · rw [checked_verdict i v r k h]
    rcases (witness_iff ..).mp h with ⟨rfl, hr⟩ | ⟨rfl, hr⟩
    · simp [hr, initial_verdict]
    · simp [hr, store_verdict]
  · have hp : (candidate i v r k).checkPartition pre = true := rfl
    obtain ⟨hi, hv⟩ := not_or.mp (mt (witness_iff ..).mpr h)
    rw [ite_eq_right hv, ite_eq_right hi, verdict, rejected _ hp (Bool.eq_false_iff.mpr h)]
    rfl

end Silmaril.Proofs.Cerberus.Bmc.PwTCell
