module

public import Silmaril.Wasm.Execution.ForthFunctions.Models.Defs

/-! # Satisfaction and safety for linked Forth models -/

public section

namespace Silmaril.Wasm.Execution.ForthFunctions.Models

open Silmaril.Calculi Forth.TypedInstitution

variable {N H : Type} {X : Forth.Alphabet} {Y : Forth.TypedInstitution.Signature Typed.Cell} {k : Fragment}

/-- Actual Core executions and successful budget searches give the same observations. -/
theorem operational_eq_computed : @operational N H = computed :=
  funext fun l => funext fun _ => funext fun _ => funext fun _ => propext (exec_iff l.valid)

theorem satisfaction_iff (m : Forth.Institution.Model X (@alphabet N H)) (φ : Forth.Institution.Sentence X) :
    m.Sat (observe operational) φ ↔ m.Sat (observe computed) φ := by rw [operational_eq_computed]

theorem typed_satisfaction_iff (m : Model Y (@Linked.signature N H)) (φ : Sentence k Y) :
    m.Sat (typed k operational) φ ↔ m.Sat (typed k computed) φ := by rw [operational_eq_computed]

/-- Equality on the whole diagram, including changes of alphabet. -/
theorem institution_eq :
    (observe (@operational N H)).institution = (observe (@computed N H)).institution := by
  rw [operational_eq_computed]

theorem typed_institution_eq :
    (typed k (@operational N H)).institution = (typed k (@computed N H)).institution := by
  rw [operational_eq_computed]

/-- Even after public names are interpreted, any observed typed outcome
is a stack of the prescribed shape or a genuine Wasm failure. -/
theorem typed_safe (m : Model Y (@Linked.signature N H)) {i j : List Typed.Cell} (w : Arrow k Y i j)
    {xs : List Core.Val} {r : Answer H} (h : (xs, r) ∈ m.behavior (typed k operational) w) :
    Typed.Safe m.target.ready m.target.calls j (.inl r) := by
  rw [operational_eq_computed] at h
  obtain ⟨fit, _, _, run⟩ := h
  exact Typed.run?_safe m.target.valid m.target.typed (w.map m.names).typed.some fit run

end Silmaril.Wasm.Execution.ForthFunctions.Models
