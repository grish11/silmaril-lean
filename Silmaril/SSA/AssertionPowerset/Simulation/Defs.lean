module

public import Silmaril.SSA.AssertionPowerset.Framed.Thms
public import Silmaril.SSA.AssertionPowerset.Iteration.Thms

@[expose] public section

namespace Silmaril.SSA.AssertionPowerset

universe u
variable {H X Y Z : Type u}

/-- Apply the simulation to a continuing state, leaving final exits alone. -/
noncomputable def liftSim (m : X → Beh H Z) : Y ⊕ X → Beh H (Y ⊕ Z)
  | .inl y => ret (.inl y)
  | .inr x => seq (m x) (fun z => ret (.inr z))

def Invariant [SSA.SepAlg H] (I : Post H X) (c : X → Beh H (Y ⊕ X))
    (Q : Post H Y) : Prop :=
  ∀ x, Triple (I x) (c x) (Sum.elim Q I)

end Silmaril.SSA.AssertionPowerset
