module

public import Silmaril.SSA.NominalResumptions.Defs
import Silmaril.Proofs.SSA.NominalResumptions.Accessible

@[expose] public section

namespace Silmaril.SSA.NominalResumptions

open _root_.SSA _root_.SSA.Nom HeapSlice CategoryTheory Limits

variable {A : Type} {κ : Cardinal.{0}} [Fact κ.IsRegular]

/-- Small simultaneous inputs and preservation of injections suffice.
The rank also bounds the permutation group, to lift equivariance equations. -/
theorem accessibleAt (F : NomSet A ⥤ NomSet A) (ha : HasCardinalLT (FinPerm A) κ)
    (inputs : SmallInputs F κ) (inj : KeepsInjections F) : F.IsCardinalAccessible κ :=
  Proofs.accessibleAt F ha inputs inj

theorem smallInputs_of_uses (F : NomSet A ⥤ NomSet A) (ha : HasCardinalLT (FinPerm A) κ)
    (h : ∀ X (x : F.obj X), ∃ (I : Type) (f : I → X), HasCardinalLT I κ ∧ Uses F x f) :
    SmallInputs F κ :=
  Proofs.smallInputs_of_uses F ha h

end Silmaril.SSA.NominalResumptions
