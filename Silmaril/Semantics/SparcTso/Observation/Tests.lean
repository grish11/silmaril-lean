module

import Silmaril.Semantics.Pomset.Thms
import Silmaril.Semantics.SparcTso.Observation.Thms
import Silmaril.Semantics.SparcTso.Quotation.Defs

/-! # Quoted loops in the execution model -/

open Silmaril.Semantics Silmaril.Semantics.SparcTso

namespace SparcObservationTests

open scoped Silmaril.Semantics.While

private def forever : Cmd String UInt8 := while%[while true do { skip }]

example (σ : BState String UInt8) (hf : σ.Finite) :
    forever.exec = ∅ ∧ ∃ E ∈ Phased.chainsFrom forever.ptso σ, Infinite E.E :=
  ⟨Cmd.while_true_exec _, Cmd.while_true_skip_infinite σ hf⟩

example (σ : BState String UInt8) (hf : σ.Finite) :
    (σ, σ) ∈ (while%[while false do { ‹forever› }] : Cmd String UInt8).exec :=
  Cmd.while_false_exec forever σ hf

example : (while%[while true do { fence }] : FCmd String UInt8).exec = ∅ :=
  FCmd.while_true_exec _

-- §3.6, line 970. Denotation admits infinite spinning. The sequence
-- reading of phased execution excludes it even without inspecting the labels.
private def spin (y : String) : Cmd String Int :=
  while%[loc(y) := 1 ∥ while loc(y) = 0 do { skip }]

example (y : String) : ∃ P ∈ (spin y).ptso, ¬ Finite P.E :=
  Cmd.par_while_infinite _ _ _ ⟨_, _, 1, rfl, rfl⟩
    ⟨_, _, 0, _, 0, ⟨0, rfl⟩, rfl, rfl⟩ ⟨_, rfl⟩

example (y : String) {σ : BState String Int} {E : Phased.EPomset String Int (BState String Int)}
    (h : E ∈ Phased.chainsFrom (spin y).ptso σ) : Finite (Phased.proj E).E := by
  have : Subsingleton E.E := Cmd.par_chainsFrom_subsingleton _ _ h
  exact tso_proj_finite h.1 (Pomset.Iso.refl _) inferInstance

end SparcObservationTests
