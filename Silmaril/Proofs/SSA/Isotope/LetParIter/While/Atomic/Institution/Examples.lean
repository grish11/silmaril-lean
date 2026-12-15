module

import Silmaril.SSA.Isotope.LetParIter.While.Atomic.Institution.Thms
import Silmaril.Logic.WhileInstitution.Signatures.Defs

/-! # An included byte loop satisfies the equation with a single assignment -/

namespace Silmaril.Isotope.LetParIter.While.Atomic.Institution

open CategoryTheory Silmaril.Logic.WhileInstitution
open Silmaril.Logic.WhileInstitution.Signatures
open Silmaril.Logic.Institution.Observational (Sentence)
open Silmaril.Semantics.While (Program)
open Silmaril.Semantics.While.Syntax (Cmd)
open Silmaril.Semantics.While.Atomic (Store)

private abbrev A := atoms (𝟭 Type) UInt8 (fixed Type Empty)
private abbrev G := guards (𝟭 Type) UInt8
private abbrev Heap := Store String UInt8
private def claim (x : String) : Sentence (Program String UInt8 Empty) :=
  .eq (countdown x) (.atom (.assign x (.val 0)))

/-- Both programs terminate from every heap and set just the named byte to zero. -/
private theorem countdown_eq_write (x : String) :
    (parInst A G (Heap × Heap)).Sat (S := String)
      (Brookes.parModel (Semantics.While.Atomic.Trace.act (ι := String) Empty.elim)
        Semantics.While.Atomic.Trace.observe) ((claim x).map Cmd.toPar) := by
  refine (Brookes.sat_toPar A G String _ _ (claim x)).mpr ?_
  change Sentence.Holds (Brookes.seqModel (Semantics.While.Atomic.Trace.act Empty.elim)
    Semantics.While.Atomic.Trace.observe) (claim x)
  rw [← atomic_seqModel_eq]
  apply Set.ext
  rintro ⟨s, t⟩
  change ((), t) ∈ (denote Empty.elim (countdown x)).run s ↔
    ((), t) ∈ Part.some ((), Function.update s x 0)
  rw [countdown_run]

end Silmaril.Isotope.LetParIter.While.Atomic.Institution
