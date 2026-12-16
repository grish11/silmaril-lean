module

public import Silmaril.SSA.ExpressionReflection.Selection.Thms

/-! Open substitutions with constructor images, interpreted in syntax or in sets. -/

@[expose] public section

namespace SSA.ExpressionReflection

variable {S : Sig} {Γ Δ Θ : Ctx S} {A : S.Ty}

/-- One constructor value for each formal parameter. -/
def Inputs (Γ Δ : Ctx S) := ∀ ⦃A : S.Ty⦄, Var Γ A → Data Δ A

def Inputs.val (i : Inputs Γ Δ) : Subst Γ Δ := fun A x => reify A (i x)

def Inputs.cons (i : Inputs Γ Δ) (v : Data Δ A) : Inputs (A :: Γ) Δ
  | _, .z => v
  | _, .s x => i x

def Inputs.push (i : Inputs Γ Δ) (ρ : Ren Δ Θ) : Inputs Γ Θ :=
  fun A x => move ρ A (i x)

def Naming (M : Model S) (Δ : Ctx S) := ∀ b, Names Δ b → M.base b

def Naming.pre {M : Model S} (n : Naming M Θ) (ρ : Ren Δ Θ) : Naming M Δ :=
  fun b x => n b (ρ x)

/-- Interpret the substitution as a point of the semantic input context. -/
noncomputable def point {M : Model S} (n : Naming M Δ) :
    {Γ : Ctx S} → Inputs Γ Δ → M.interp.ctx Γ
  | [], _ => ()
  | A :: _, i => (point n (fun _ x => i (.s x)), mapData n A (i .z))

end SSA.ExpressionReflection
