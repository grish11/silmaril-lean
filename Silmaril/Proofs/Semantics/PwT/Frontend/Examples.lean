module

import Silmaril.Semantics.PwT.Frontend.Thms
import Silmaril.Semantics.PwT.Copy.Thms

/-! Regressions through the public headers. -/

namespace Silmaril.Proofs.Semantics.PwT.Frontend.Examples
open Silmaril.Semantics.PwT Silmaril.Semantics.PwT.Frontend

/-- Increment a byte in place. Preserve any non-byte source value. -/
def inc (r : Reg) : Term := (Term.var r).byteAdd 1 (.var r)

example (α : ThreadId) (r : Reg) : Result α (r :=ₚ inc r) (assigned r (inc r)) :=
  assigned_result α r _ (events_byteAdd _ _ _ rfl rfl)

example (α : ThreadId) (r : Reg) (P : Model) (h : Result α (r :=ₚ inc r) P)
    (w : World) (hw : w.reg r = 255) (D : EventSet) :
    (P.transform D (.eqEE (.reg r) (.val 0))).Holds w := by
  rw [(assign_effect h).2.2]
  have wrap : (inc r).eval w = 0 := by
    rw [inc, eval_byteAdd]
    simp [Term.var, Term.eval, Expr.eval, hw]
  simp [Formula.Holds, Formula.eval, Expr.eval, World.setReg, wrap]

example (r : Reg) (w : World) (hw : w.reg r = 256) : (inc r).eval w = 256 := by
  rw [inc, eval_byteAdd]
  simp [Term.var, Term.eval, Expr.eval, hw]

/-- Substitution is simultaneous, even if the replacement mentions r. -/
example (r : Reg) (w : World) :
    ((Term.eq (.var r) (.lit 0)).substReg r (inc r)).eval w =
      if (inc r).eval w = 0 then 1 else 0 := by
  rw [Silmaril.Semantics.PwT.Frontend.eval_substReg]
  simp [Term.eq, Term.var, Term.lit, Term.eval, Expr.eval, World.setReg]

example (α : ThreadId) (r s : Reg) :
    let g := Term.eq (.var r) (.var s)
    Result α (.ite g (r :=ₚ inc r) (r :=ₚ Term.var s))
      (assigned r (g.select (inc r) (.var s))) :=
  conditional_result α r _ _ _ rfl (events_byteAdd _ _ _ rfl rfl) rfl

def incrementAndPublish (r : Reg) (x : Cell) : Command :=
  .seq (r :=ₚ (Term.var r).byteAdd 1 (.var r)) (.store x .release (.var r))

/-- A store labelled v can terminate in this witness exactly when the
incremented register has value v. -/
example (α : ThreadId) (r : Reg) (x : Cell) (e : Event) (v : UInt8) :
    ∃ P, Result α (incrementAndPublish r x) P ∧ P.events = [e] ∧
      ∀ w, P.termination.Holds w ↔ (inc r).eval w = v.toNat := by
  have hv : ∃ w, (Term.var r).eval w = v.toNat :=
    ⟨⟨fun _ => 0, fun _ => v.toNat, fun _ => 0, fun _ => false⟩, rfl⟩
  have wr := stored_result α x .release (.var r) e v.toNat rfl hv
  obtain ⟨P, h, es, _, _, term⟩ :=
    prefix_assignment wr r (inc r) (events_byteAdd _ _ _ rfl rfl)
  refine ⟨P, h, es, fun w => ?_⟩
  rw [term, stored_terminates]
  simp [Term.var, Term.eval, Expr.eval, World.setReg]

/-- Same numeric ID for a location and a register. At r = 0 the event
labelled 1 is disabled, but W4 still writes 2, clears Q and leaves r alone. -/
def payload (r : Reg) : Term := (Term.var r).select (.byte 1) (.byte 2)

example (α : ThreadId) (r : Reg) (w : World) (hw : w.reg r = 0) (D : EventSet) :
    let P := stored α ⟨r⟩ .release (payload r) 7 1
    Result α (.store ⟨r⟩ .release (payload r)) P ∧ ¬ P.termination.Holds w ∧
      (P.transform D ((Formula.eqLE r (.val 2)).conj
        ((Formula.q r).neg.conj (.eqEE (.reg r) (.val 0))))).Holds w := by
  let P := stored α ⟨r⟩ .release (payload r) 7 1
  have one : (payload r).eval (w.setReg r 1) = 1 := by
    simp [payload, Term.select, Term.var, Term.byte, Term.lit, Term.eval, Expr.eval, World.setReg]
  have two : (payload r).eval w = 2 := by
    simp [payload, Term.select, Term.var, Term.byte, Term.lit, Term.eval, Expr.eval, hw]
  have h : Result α (.store ⟨r⟩ .release (payload r)) P :=
    stored_result α _ _ _ _ _ rfl ⟨_, one⟩
  have off : ¬ P.termination.Holds w := by simp [P, stored_terminates, two]
  have disabled : P.enabled.eval w = false :=
    Bool.eq_false_iff.mpr (fun on => off (((store_effect h).1 w).mpr on))
  refine ⟨h, off, ((store_effect h).2 D _ w).mpr ?_⟩
  simp [two, disabled, Formula.Holds, Formula.eval, Formula.conj, Expr.eval,
    World.setLoc, World.setQ, hw]

/-- Both dependency choices from the existing copy calculation. -/
example (c : Copy) (edge : Bool) :
    Result c.thread (Shared.copy ⟨c.dst⟩ ⟨c.src⟩ c.reg).command (c.pair edge) :=
  (shared_result _ _ _).mpr (c.pair_denotes edge)

example (α : ThreadId) (e : Event) (r : Reg) (P : Model) :
    ¬ Result α (r :=ₚ Term.event e) P := fun h => List.cons_ne_nil _ _ h.1

example (α : ThreadId) (e : Event) (x : Cell) (P : Model) :
    ¬ Result α (.store x .relaxed (.event e)) P := by
  rintro ⟨_, h⟩
  exact List.cons_ne_nil _ _ h.noERegs

example (α : ThreadId) (e : Event) :
    Result α (.ite (.event e) .skip .skip) Model.init := by
  refine ⟨Model.init, Model.init, skip_init, skip_init, ?_, ?_, ?_, ?_, ?_, init_wf⟩
  · constructor <;> simp [Model.init, Model.ofNamed, Model.dep]
  · constructor <;> simp [Model.init, Model.ofNamed]
  · intro d w
    simp [ifPre, Model.init, Model.ofNamed]
  · intro D p w
    simp only [choose, holds_disj, holds_conj, holds_neg]
    grind
  · intro w
    simp only [holds_disj, holds_conj, holds_neg]
    grind

end Silmaril.Proofs.Semantics.PwT.Frontend.Examples
