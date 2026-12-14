module

public import Silmaril.X86.BrookesRA.Publication.Defs

import Silmaril.Proofs.X86.BrookesRA.Publication.Basic

public section

namespace Silmaril.X86.BrookesRA.Publication

open Silmaril.Semantics.BrookesRA
open Silmaril.Semantics.BrookesRA.Publication

theorem admissible (v : UInt8) (seen : Bool) :
    (candidate v seen).Wf = true ∧ (candidate v seen).Ra :=
  Proofs.admissible v seen

/-- Both graph observations are realized at once by the closed typed
program, whose joined view points at the coherence-last byte. -/
theorem realizes {M : Model} (m : M.hasConcrete) (v : UInt8) (seen : Bool) :
    Hits (race M v ()) zero start one (finish v) ((), read (candidate v seen)) ∧
      points one (release v) ∧ (release v).val = finalValue (candidate v seen) :=
  Proofs.realizes m v seen

end Silmaril.X86.BrookesRA.Publication
