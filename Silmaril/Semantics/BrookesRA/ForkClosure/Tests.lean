module

public import Silmaril.Semantics.BrookesRA.ForkClosure.Thms

public section

namespace Silmaril.Semantics.BrookesRA.ForkClosure

/-- Proposition 7.5's parallel comparison at X₁ = X₂ = Unit and P₁ = P₂ = P.
The constant continuation supplies the accompanying bind premise. -/
theorem unit_witness :
    Finite Bool ∧ Finite UInt8 ∧
    ∃ (P : Behavior Bool UInt8 .generating Unit) (f : Unit → Behavior Bool UInt8 .generating Unit),
      f () = P ∧ traces (asNull P).accepts = traces P.accepts ∧
      (traces P.accepts).Countable ∧ (∀ t r, P.accepts t r → Valid t) ∧
      saturate .generating P.accepts = P.accepts ∧
      WellFormed weakMem ∧ Valid (forkFrame weakMem) ∧
      (parallel P P).accepts (forkFrame weakMem) ((), ()) ∧
      ¬ (parallel (asNull P) (asNull P)).accepts (forkFrame weakMem) ((), ()) := by
  obtain ⟨same, small, valid, closed⟩ := input_properties (operand ())
  exact ⟨alphabets_finite.1, alphabets_finite.2, operand (), fun _ => operand (), rfl, same,
    small, valid, closed, memories.2.2.2.1, frames.2, (separation () ()).2⟩

/-- Closing the null output admits the very trace that separates the two forks. -/
theorem unit_saturation :
    let P := operand ()
    let N := (parallel (asNull P) (asNull P)).accepts
    ¬ N (forkFrame weakMem) ((), ()) ∧ saturate .generating N (forkFrame weakMem) ((), ()) := by
  dsimp only
  rw [saturate_null_parallel]
  exact (separation () ()).2.symm

end Silmaril.Semantics.BrookesRA.ForkClosure
