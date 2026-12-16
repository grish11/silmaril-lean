module

public import Silmaril.SSA.PowersetFlowcharts.Defs

/-! # Varying specifications in Neel Krishnaswami's powerset model

The implementation and the contract can change independently. Even
the ghost types can differ. The outer predicates still have to refer
to the same pure inputs, exits and heaps. See NOTICES/KrishnaswamiSSA.
-/

@[expose] public section

namespace Silmaril.SSA.PowersetFlowcharts

open _root_.SSA AssertionPowerset PowersetComparison

variable {H : Type} [SepAlg H] {S : Sig} (C : Spec H S)
  {Γ : Ctx S} {L : S.LTy} {P : S.CTy}

abbrev Contracts := (f : S.EOp) → C.impl.ty (S.esrc f) → Contract H (C.impl.ty (S.etrg f))

/-- Interpret the same pure syntax, with new actions and contracts. -/
@[reducible] noncomputable def interpret (a : Actions C) (k : Contracts C) : Spec H S :=
  { replace C a with contract := k }

/-- Transfer the immutable values through the shared erased environment. -/
noncomputable def inputs (a : Actions C) (k : Contracts C) (γ : C.Env Γ) : (interpret C a k).Env Γ :=
  (interpret C a k).restore ((replace C a).forget (env a γ))

/-- Keep the other symbols as they were. On a free symbol §1.1
can use the unit ghost and the false precondition. -/
noncomputable def unrestricted (F : Set S.EOp) : Contracts C :=
  open Classical in fun f => if f ∈ F then fun _ => ⟨Unit, fun _ => ∅, fun _ _ => ∅⟩
    else C.contract f

/-- Compare over all valid action/contract pairs, varying only the
selected symbols. This quantifies I2 and adds no other constraints. -/
def Varying (F : Set S.EOp) (t s : LTm S Γ L P)
    (W : C.Refine Γ P) (R : C.Refine Γ (.lab L)) : Prop :=
  ∀ (a : Actions C) (k : Contracts C), (∀ f ∉ F, a f = C.impl.eop f) →
    (∀ f ∉ F, k f = C.contract f) → (interpret C a k).Valid → ∀ γ x,
      Equal (W γ x) ((interpret C a k).run t (inputs C a k γ) x)
        ((interpret C a k).run s (inputs C a k γ) x) (R γ)

end Silmaril.SSA.PowersetFlowcharts
