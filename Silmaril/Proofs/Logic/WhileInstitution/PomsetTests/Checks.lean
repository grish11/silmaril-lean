module

import Silmaril.Logic.WhileInstitution.PomsetTests

/-! # Label collisions, vacuous refinements and infinite tests -/

namespace Silmaril.Proofs.Logic.WhileInstitution.PomsetTests

open CategoryTheory Silmaril.Semantics Silmaril.Logic.WhileInstitution
open Silmaril.Logic.WhileInstitution.PomsetTests

private abbrev G := 𝟭 Type
private def collapse : UInt8 ⟶ Unit := ↾(fun _ => ())

-- Every byte names the same singleton after relabelling.
example (b : UInt8) :
    (seqInst probes.{0, 0} G Unit).map collapse (seqTest G (Pomset.single b)) =
      seqTest G (Pomset.single ()) := rfl

-- Swapping the two summands renames occurrences and leaves the comparison unchanged.
example (P Q : Pomset.{0} UInt8) : parTest G (P.par Q) = parTest G (Q.par P) :=
  (parTest_eq_iff G _ _).mpr ⟨Pomset.parComm P Q⟩

-- With no skip observations, even a probe with no observations passes.
example (P : Pomset.{0} UInt8) : P ∈ (pull G (fun _ => ∅)).val :=
  fun _ h => h

-- A premise about the empty order cannot entail admission of an infinite chain.
example : ¬ (parInst probes.{0, 0} G Unit).Entails (S := UInt8)
    (parTest G '' {Pomset.empty}) (parTest G (Pomset.ofStream (fun _ => 0))) := by
  intro h
  obtain ⟨_, rfl, ⟨i⟩⟩ := (Silmaril.Logic.Pomset.entails_iff _ _).mp
    ((par_entails_iff G _ _).mpr h)
  exact PEmpty.elim (i.toEquiv.symm ⟨0⟩)

-- Labels can live above the event universe.
example (B : Silmaril.Logic.Pomset.Behaviour.{0} Type) :
    (seqComorphism (𝟭 (Type 1))).mod Type (expand (𝟭 (Type 1)) B) = B :=
  pull_expand _ B

end Silmaril.Proofs.Logic.WhileInstitution.PomsetTests
