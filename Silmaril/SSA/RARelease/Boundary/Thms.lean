module

public import Silmaril.SSA.RARelease.Boundary.Defs
import Silmaril.Proofs.SSA.RARelease.Clock
import Silmaril.Proofs.SSA.RARelease.Publication

/-! Quantifier tests for the RA comparison. -/

@[expose] public section

namespace SSA.RARelease.Boundary

open RADKL Traces
open RADKL.Boundary (pair old)

/-- On the *same snapshot*, even every frame of a compact packing can
miss a failure seen at a spaced packing with empty frame. -/
theorem clock_boundary :
    (∃ h, Represents dense (pair 1) old.view h ∧
      (raW ℕ Bool).Refines (compile straight) (compile inspect) {h}) ∧
    (∃ h, Represents (spaced (pair 1)) (pair 1) old.view h ∧
      ¬ (raW ℕ Bool).RefAt (compile straight) (compile inspect) h) :=
  Proofs.clock_boundary

theorem heap_valid : ValidMem heap := Proofs.heap_valid

/-- For *every* packing of the witness, some execution publishes a
history the other program cannot match, even ignoring the final reader. -/
theorem histories_distinct {c h} (rep : Represents c heap (base 0).view h) :
    ∃ l, (raW ℕ Bool).Exits (compile acquireSend) h ∅ true l ∧
      ∀ B v u, (raW ℕ Bool).Exits (compile send) h B v u → ¬ Unchanged 2 l u :=
  Proofs.histories_distinct rep

/-- The converse to concrete inclusion fails even when both programs
perform the same releases and return the same constant. -/
theorem observable :
    Incl (concrete acquireSend) (concrete send) ∧ Incl (concrete send) (concrete acquireSend) ∧
    ¬ (raW ℕ Bool).Refines (compile acquireSend) (compile send) (compatible 2 Bool) :=
  Proofs.observable

theorem abstract_strict :
    Incl (abstractDen acquireSend) (abstractDen send) ∧
    ¬ (raW ℕ Bool).Refines (compile acquireSend) (compile send) (compatible 2 Bool) :=
  ⟨observable.1.close, observable.2.2⟩

end SSA.RARelease.Boundary
