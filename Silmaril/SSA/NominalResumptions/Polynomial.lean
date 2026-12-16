module

public import Silmaril.SSA.NominalResumptions.Nodes
import Silmaril.Proofs.SSA.NominalResumptions.Nodes

@[expose] public section

namespace Silmaril.SSA.NominalResumptions

open _root_.SSA _root_.SSA.Nom HeapSlice CategoryTheory Limits

variable {A : Type} [DecidableEq A] (Fml X : NomSet A)

theorem heads_inj : KeepsInjections (heads Fml X) :=
  Proofs.heads_inj Fml X

/-- This rank does not depend on the return type or the annotation type. -/
theorem heads_accessibleAt {κ : Cardinal.{0}} [Fact κ.IsRegular]
    (ha : HasCardinalLT (FinPerm A) κ) (hr : HasCardinalLT (Responses A) κ) :
    (heads Fml X).IsCardinalAccessible κ :=
  accessibleAt _ ha (Proofs.heads_small Fml X ha hr) (heads_inj Fml X)

end Silmaril.SSA.NominalResumptions
