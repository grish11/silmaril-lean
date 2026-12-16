module

public import Silmaril.SSA.AddressSimulation.Defs
public import Silmaril.SSA.ResourceLaws.Refill.Thms

import Silmaril.Proofs.SSA.AddressSimulation.Validity

/-! Semantic status of the remaining local proof obligation in the
loop-reset derivation for Neel Krishnaswami's theory §5.5. -/

public section

namespace SSA.AddressSimulation

open ResetSimulation Ref Nom SepAlg Silmaril.SSA.FixIgnores

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
  {S : Sig} {I : Model N S W} {Γ : Ctx S} {A : S.Ty} (P Q : Assn I (A :: Γ))
  (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (h1 : NomSepAlg.W1 N W) (h2 : NomSepAlg.W2 N W) (hq : Silmaril.SSA.FixIgnores.Precise Q)

include he hi h1 h2 hq in
/-- The local absorption equation required by the syntactic simulation
is valid for every precise footprint, including both framed triples. -/
theorem absorption_valid :
    EqLab (rest P) (hv Q (remove Q .stoup)) (remove Q .stoup) (inv P Q) :=
  Proofs.absorption_valid P Q he hi h1 h2 hq

end SSA.AddressSimulation
