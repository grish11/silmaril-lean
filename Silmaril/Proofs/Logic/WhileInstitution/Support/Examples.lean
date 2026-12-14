module

import Silmaril.Logic.WhileInstitution.Support.Thms

/-! # Kernel-checked syntax examples -/

namespace Silmaril.Proofs.Logic.WhileInstitution.Support

open Silmaril.Logic.WhileInstitution
open Silmaril.Logic.WhileInstitution.Support
open Silmaril.Semantics.While

private abbrev P := PProgram Nat UInt8 Nat

private def declared (x : Nat) : Occurrences Nat
  | .read => [x]
  | .write => [x + 1]

private def copy (dst src : Nat) : P := .atom (.assign dst (.var src))

/-- The only overlap is a read/read pair. -/
example : ¬ (summarizePar declared (.par (copy 1 0) (copy 2 0))).HasWarning := by decide

/-- Repeated accesses across sequential components introduce no fork. -/
example : ¬ (summarizePar declared (.seq (copy 1 0) (copy 0 1))).HasWarning := by decide

/-- The same branches in parallel exercise both directions of read/write overlap. -/
example :
    let s := summarizePar declared (.par (copy 1 0) (copy 0 1))
    s.Warns 0 ∧ s.Warns 1 ∧ ¬ s.Warns 2 := by decide

private def guard : BExpr Nat UInt8 :=
  .conn (· && ·) (.lit false) (.not (.rel (· == ·) (.bin (· + ·) (.var 3) (.var 3)) (.val 7)))

private def nested : P :=
  .par (.whileDo guard (.ite (.lit true) .skip (.par (.atom (.extra 0)) (copy 2 1))))
    (.atom (.assign 3 (.val 9)))

/-- The outer fork sees the guard. The inner fork sees the declared write
even inside a dead branch. No operator is evaluated by the analysis. -/
example :
    let s := summarizePar declared nested
    s.accesses .read = [3, 3, 0, 1] ∧ s.accesses .write = [1, 2, 3] ∧
      s.forks.length = 2 ∧ s.Warns 3 ∧ s.Warns 1 ∧ ¬ s.Warns 2 := by decide

/-- One opaque command can admit unordered writes by two internal threads. -/
private def internal : Effects.Execution Bool Nat where
  Event := Bool
  thread := id
  kind := fun _ => .write
  resource := fun _ => 1
  before := fun _ _ => False
  irrefl := fun _ h => h
  trans := fun h _ => h

/-- Even complete per-kind access coverage does not imply fork coverage. -/
example :
    let s := summarizePar declared (.atom (.extra 0) : P)
    (∀ e, internal.resource e ∈ s.accesses (internal.kind e)) ∧
      internal.Race 1 ∧ ¬ s.HasWarning ∧ ¬ s.CoversConcurrent internal := by
  have hr : internal.Race 1 :=
    ⟨false, true, ⟨rfl, rfl, .inl rfl⟩, Bool.false_ne_true, id, id⟩
  refine ⟨fun _ => List.mem_cons_self, hr, by decide, fun hc => ?_⟩
  have hw := Summary.warns_of_race hc hr
  exact (by decide : ¬ (summarizePar declared (.atom (.extra 0) : P)).Warns 1) hw

end Silmaril.Proofs.Logic.WhileInstitution.Support
