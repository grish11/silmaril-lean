module

public import Silmaril.SSA.ExpressionReflection.Calls.Thms
public import Silmaril.SSA.ExpressionReflection.Focus.Thms

/-! Interpret terms at open constructor inputs. -/

@[expose] public section

namespace SSA.ExpressionReflection

variable {S : Sig} {Γ Δ : Ctx S} {A : S.Ty} {M : Model S}

/-- Evaluation is Krishnaswami's ordinary λ_iter denotation at
the point selected by the naming and input substitution. -/
noncomputable def eval (n : Naming M Δ) (i : Inputs Γ Δ) (a : Tm S .imp Γ A) :
    Tree M.Reply (A.interp M.base) :=
  M.interp.interp a (point n i)

end SSA.ExpressionReflection
