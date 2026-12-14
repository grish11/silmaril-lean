module

import Silmaril.Logic.WhileInstitution.Programs

/-! Renaming can identify names even though sequential inclusion is injective.
Here guards live in a larger universe than command leaves. -/

namespace Silmaril.Proofs.Logic.WhileInstitution.Programs

open CategoryTheory Silmaril.Logic.WhileInstitution Silmaril.Semantics.While.Syntax
open Silmaril.Logic.Institution.Observational (Sentence)

private abbrev A := 𝟭 Type
private abbrev G := uliftFunctor.{1, 0}

private def rename : Option Bool ⟶ Bool := ↾(fun x => x.getD false)

private def loop : Cmd (Option Bool) (ULift.{1} (Option Bool)) :=
  .whileDo (.up none) (.atom (some true))

example : (includeSeq A G).app Bool ((seqPrograms A G).map rename loop) =
    PCmd.whileDo (.up false) (.atom true) := rfl

example : (parPrograms A G).map rename (.par loop.toPar (.atom (some false))) =
    PCmd.par (.whileDo (.up false) (.atom true)) (.atom false) := rfl

-- Translating a refinement after renaming keeps its implementation on the left.
example : (includeSeqComorphism A G Unit).sen Bool
    ((seqInst A G Unit).map rename (.le loop .skip)) =
    Sentence.le (PCmd.whileDo (.up false) (.atom true)) .skip := rfl

end Silmaril.Proofs.Logic.WhileInstitution.Programs
