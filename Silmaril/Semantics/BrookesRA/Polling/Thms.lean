module

public import Silmaril.Semantics.BrookesRA.Polling.Defs

import Silmaril.Proofs.Semantics.BrookesRA.Polling.Basic

public section
noncomputable section

namespace Silmaril.Semantics.BrookesRA.Polling

open Classical Publication
attribute [local instance] byte_countable
variable {M : Model}

theorem next : Release one (finish 1) updated :=
  Proofs.next

/-- Any finite number of stale polls can precede the acquire. -/
theorem poll_hits (m : M.hasConcrete) (n : Nat) :
    Hits (While.approx (fun _ : Unit => While.guard (M := M) waiting) ret (n + 1) ())
      zero (finish 1) one (finish 1) () :=
  Proofs.poll_hits m n

theorem cas_hits (m : M.hasConcrete) :
    Hits (cas (M := M) () 1 2) one (finish 1) two finalMem 1 :=
  Proofs.cas_hits m

theorem test_hits (m : M.hasConcrete) :
    Hits (While.program (extra M) test) zero start two finalMem () :=
  Proofs.test_hits m

/-- The successful CAS returns 1 and writes 2. A fresh post-join load can return 2. -/
theorem observed_two (m : M.hasConcrete) :
    While.readsAfter (extra M) test () zero start 2 :=
  Proofs.observed_two m

end Silmaril.Semantics.BrookesRA.Polling
