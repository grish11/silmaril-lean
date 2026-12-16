module

public import Silmaril.SSA.CalculiTranslations.Defs
public import Silmaril.SSA.SSASharing.Defs

import Silmaril.Proofs.SSA.CalculiTranslations.Size

/-! # Syntax size of CPS and shared subterms
New proofs for Neel Krishnaswami’s *ssa-v2* sequential calculi. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.CalculiTranslations

variable {S : Sig} {ε : Eff} {Γ : Ctx S} {A : S.Ty}

open Sharing
variable {L : S.LTy} {P : S.CTy} {Δ : Ctx S}

/-- CPS adds at most fifteen syntax nodes per input node, independently of the continuation. -/
theorem Cren_size (a : Tm S ε Γ A) (ρ : Ren Γ Δ) (r : Reg S (A :: Δ) L) :
    labSize (a.Cren ρ r) ≤ labSize r + 15 * tmSize a :=
  Proofs.Cren_size a ρ r

/-- Sharing a join gives linear size even when inlining it gives exponential size. -/
theorem tests_size (S : Sig) (n : Nat) :
    labSize (tests S true n) = 3 + 10 * n ∧ labSize (tests S false n) + 2 = 5 * 2 ^ n :=
  Proofs.tests_size S n

/-- Sharing a value by let gives linear size where inlining gives exponential size. -/
theorem pairs_size (S : Sig) (n : Nat) :
    tmSize (pairs S true n) = 1 + 4 * n ∧ tmSize (pairs S false n) + 1 = 2 * 2 ^ n :=
  Proofs.pairs_size S n

/-- Both presentations of the binary tree denote the same pure value. -/
theorem pairs_equation (S : Sig) (n : Nat) : VEqv (pairs S true n) (pairs S false n) :=
  Proofs.pairs_equation S n

/-- Inlining the joins preserves the region equation. -/
theorem tests_equation (S : Sig) (n : Nat) : LEqv (tests S true n) (tests S false n) :=
  Proofs.tests_equation S n

end SSA.CalculiTranslations
