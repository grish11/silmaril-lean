module

public import Silmaril.Proofs.SSA.PowersetFlowcharts.Guard

/-! Extend the spare-heap argument of PowersetComparison.UnitAction.
Heap operations remain unchanged, even inside intermediate terms. -/

public section

namespace Silmaril.SSA.PowersetFlowcharts.Guard.Proofs

open _root_.SSA SSA.SepAlg AssertionPowerset PowersetComparison Silmaril.Relational.UB

variable (D : HeapTheory.Data) [DecidableEq D.Loc] (l : D.Loc) (v : D.Val)
  (G : Type) (c : Beh D.State Unit)

private noncomputable abbrev add : Beh D.State Unit := Ghost.inhale {Heap.cell l v}

private theorem valid_insert :
    ValidUp (replace (spec D (keep G) c) (insertCell D (keep G) c l v)) := by
  intro f z i
  cases f with
  | some k => exact triple_frame (HeapTheory.valid D k z i) Set.univ
  | none =>
    apply triple_mono (triple_frame (Ghost.inhale_valid {Heap.cell l v}) Set.univ) (fun _ h => h)
    exact fun _ w _ => ⟨emp, w, rfl, trivial, join_comm (join_emp w)⟩

private theorem distinct : add D l v emp ≠ seq (add D l v) (fun _ => add D l v) emp := by
  intro e
  have no : Catastrophic.wp (fun _ => False) (seq (add D l v) (fun _ => add D l v) emp) := by
    rw [seq, Catastrophic.wp_bind]
    rintro ⟨_, w⟩ ⟨_, rfl, j⟩ ⟨_, u⟩ ⟨_, rfl, k⟩
    have eq : w = Heap.cell l v := join_func j (join_emp _)
    have vacant := (Heap.union_cell.mp k).1
    change w.get l = none at vacant
    rw [eq, Heap.cell, Heap.get_put] at vacant
    cases vacant
  rw [← e] at no
  exact no ((), Heap.cell l v) ⟨_, rfl, join_emp _⟩

variable {G c} {A : (spec D (keep G) c).Schemas}

theorem separates (i : G)
    (ok : (replace (spec D (keep G) c) (insertCell D (keep G) c l v)).Models
      (transport (insertCell D (keep G) c l v) A)) {fr : Bool} :
    ¬ (spec D (keep G) c).EqDer A false fr ⟨once D, .unit, .unit⟩ ⟨twice D, .unit, .unit⟩
      (entry (keep G)) (fun _ => {emp}) := by
  intro d
  have e := equal_up (valid_insert D l v G c) ok (change_model (insertCell D (keep G) c l v) d)
  have mem : emp ∈ entry (keep (H := D.State) G) := by
    rw [entry_keep]
    exact Set.mem_iUnion_of_mem i rfl
  have k := e.2.2 emp ⟨emp, emp, mem, trivial, join_emp _⟩ emp emp (join_emp _)
  change (spec D (keep G) (add D l v)).run (once D) .unit .unit emp =
    (spec D (keep G) (add D l v)).run (twice D) .unit .unit emp at k
  rw [run_once, run_twice] at k
  exact distinct D l v k

private theorem no_schemas :
    (replace (spec D (keep G) c) (insertCell D (keep G) c l v)).Models
      (transport (insertCell D (keep G) c l v) (spec D (keep G) c).noSchemas) := by
  rintro _ _ _ _ ⟨_, _, h, _⟩
  exact h.elim

include l v

theorem proves_iff :
    (spec D (keep G) c).Proves (spec D (keep G) c).noSchemas false (once D) (twice D)
      (fun _ _ => entry (keep G)) (fun _ _ => {emp}) ↔ IsEmpty G := by
  constructor
  · exact fun d => ⟨fun i => separates D l v i (no_schemas D l v) (d .unit .unit)⟩
  · intro h γ x
    exact .cover fun w hw => (h.false ((entry_iff (keep G) w).mp hw).2.choose).elim

theorem finite_iff :
    PowersetFrame.Free (spec D (keep G) c) (fun _ _ _ _ => False) true (I := Unit)
      (once D) (twice D) (fun _ _ _ => entry (keep G)) (fun _ _ _ => {emp}) ↔ IsEmpty G := by
  constructor
  · intro d
    have atUnit := d.specialize (A := (spec D (keep G) c).noSchemas) (fun _ _ _ _ h => h.elim)
      () .unit .unit
    exact ⟨fun i => separates D l v i (no_schemas D l v) atUnit⟩
  · intro h
    refine .conseq (.empty _ _ _) ?_ le_rfl
    exact fun _ _ _ w hw => h.false ((entry_iff (keep G) w).mp hw).2.choose

end Silmaril.SSA.PowersetFlowcharts.Guard.Proofs
