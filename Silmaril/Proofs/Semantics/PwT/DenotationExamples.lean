module

import Silmaril.Semantics.PwT.Denotation.Thms

/-! Client examples for the fixed-location Coq relations. -/

namespace Silmaril.Semantics.PwT

private def r : Reg := ⟨2, by decide⟩
private def x : Loc := ⟨1, by decide⟩

example : (Stmt.seq (.read r x .relaxed) (.write x .relaxed (.reg r))).usedRegs = [r, r] :=
  by decide

-- One acquiring load named twice. R1 restricts the names, not the list length.
private noncomputable def load : Model := by
  classical
  exact Model.ofNamed [7, 7] (fun _ => ⟨.load false .acquire x 3, initThread⟩)
    (fun _ _ => False) (fun _ h => h) (fun h _ => h)
    (fun e => if e = 7 then .q x else .tt)
    (fun D => readPT [7, 7] r x (fun _ => 3) (fun _ => .tt) D r) .tt

private theorem acquire_read : Read load initThread r .acquire x (fun _ => 3) (fun _ => .tt) := by
  constructor
  · simp [load, Model.ofNamed, Exclusive]
  · intro e he
    simp [load, Model.ofNamed] at he
    subst e
    simp [load, ofNamed_label]
  · intro e w
    simp [readPre, load, Model.ofNamed]
  · intro e he w
    simp [load, Model.ofNamed] at he
    simp [load, Model.ofNamed, he]
  · intro D inst p s
    have same : inst = (fun e => Classical.propDecidable (D e)) := Subsingleton.elim _ _
    subst inst
    classical
    exact readPT_fallback [7, 7] r x (fun _ => 3) (fun _ => .tt) D r s
      (by simp [Formula.Tautology]) p
  · intro w; simp [load, Model.ofNamed]
  · intro d e
    simp [load, ofNamed_dep]
  · intro _; rfl

example : Denotes initThread (.read r x .acquire) load := .read acquire_read
example : load.WF := denotes_wf (.read acquire_read)
example : Finite load.core.E := core_finite load
example : ¬ load.Complete := read_incomplete acquire_read

example : Denotes initThread (.seq .skip (.seq (.read r x .acquire) .skip)) load :=
  (skip_seq_id_left _ _ _).mpr ((skip_seq_id_right _ _ _).mpr (.read acquire_read))

-- A label-consistent world must assign 3 to the event register.
example : ¬ load.Consistent (.eqEE (.ereg 7) (.val 4)) := by
  rw [consistent_iff]
  rintro ⟨w, agree, post⟩
  have hit := agree 7 3 ((mem_theta load 7 3).mpr
    ⟨by simp [load, Model.ofNamed], false, .acquire, x, by simp [load, ofNamed_label]⟩)
  simp [Formula.Holds, Formula.eval, Expr.eval, hit] at post

-- The core forgets logical fields. Identical cores need not have equivalent termination.
example : Model.init.core = (Model.localInit []).core := rfl

example : ¬ Model.init.Equivalent (Model.localInit []) := by
  intro h
  let w : World := ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => false⟩
  exact holds_ff w ((h.termination w).mp (holds_tt w))

end Silmaril.Semantics.PwT
