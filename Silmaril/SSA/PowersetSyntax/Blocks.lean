module

public import Silmaril.SSA.PowersetSyntax.Refinements

/-!
# Structural steps at one syntax node

The arbitrary closure and the normal block use the same head rule H.
A normal block first narrows the stoup, binds zero or more fresh
parameters, combines finitely many such clauses, then strengthens
the input. Only regions have an empty disjunction (§3.6).
-/

@[expose] public section

namespace Silmaril.SSA.PowersetSyntax

open _root_.SSA

variable {S : Sig} {D : Language S} {Γ : Ctx S} {L : S.LTy} {P : S.CTy}

abbrev Relation (D : Language S) (Γ : Ctx S) (L : S.LTy) (P : S.CTy) :=
  ∀ Δ, Names D Γ Δ → Refine D Δ P → Label D Δ L → Prop

def EmptyInput {Δ : List D.Kind} : (P : S.CTy) → Refine D Δ P → Prop
  | .reg, U => U = .bot
  | .lab _, _ => False

variable (A : Sequents D) (H : Relation D Γ L P)

/-- Arbitrary interleavings of the structural rules (§§3.5–6).
Input consequence and stoup narrowing can be taken independently. -/
inductive Closure : Relation D Γ L P
  | head {Δ ρ U Q} : H Δ ρ U Q → Closure Δ ρ U Q
  | empty {Δ ρ U Q} : EmptyInput P U → Closure Δ ρ U Q
  | conseq {Δ ρ U V Q R} :
      Closure Δ ρ V Q → Below A P U V → Below A (.lab L) Q R → Closure Δ ρ U R
  | either {Δ ρ U V Q} :
      Closure Δ ρ U Q → Closure Δ ρ V Q → Closure Δ ρ (join P U V) Q
  | exists_ {Δ a ρ U Q} :
      Closure (a :: Δ) (Names.up ρ) U (Label.up Q) → Closure Δ ρ (hide P U) Q
  | frame_ {Δ ρ U Q} (F : Form D Δ) :
      Closure Δ ρ U Q → Closure Δ ρ (frame P U F) (frame (.lab L) Q F)

/-- Narrow the stoup immediately after the head, before binding
any of the parameters in the clause. -/
def Narrowed : Relation D Γ L P := fun Δ ρ U Q =>
  ∃ R, H Δ ρ U R ∧ Below A (.lab L) R Q

/-- One head with its own finite telescope of existential parameters.
There is no inhabitance premise on any sort. -/
inductive Clause : Relation D Γ L P
  | leaf {Δ ρ U Q} : H Δ ρ U Q → Clause Δ ρ U Q
  | exists_ {Δ a ρ U Q} :
      Clause (a :: Δ) (Names.up ρ) U (Label.up Q) → Clause Δ ρ (hide P U) Q

/-- Finite disjunction, or meet on label types. -/
inductive Cover {Δ : List D.Kind} (ρ : Names D Γ Δ) (Q : Label D Δ L) : Refine D Δ P → Prop
  | leaf {U} : Clause H Δ ρ U Q → Cover ρ Q U
  | empty {U} : EmptyInput P U → Cover ρ Q U
  | either {U V} : Cover ρ Q U → Cover ρ Q V → Cover ρ Q (join P U V)

/-- Exactly one ordered block. Its final step is input consequence. -/
def Block : Relation D Γ L P := fun Δ ρ U Q =>
  ∃ V : Refine D Δ P, Below A P U V ∧ Cover (Narrowed A H) ρ Q V

end Silmaril.SSA.PowersetSyntax
