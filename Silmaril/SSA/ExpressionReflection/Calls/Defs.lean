module

public import Silmaril.SSA.ExpressionReflection.Inputs.Thms

/-! Partial interpretations along a path distinguishing two expressions. -/

@[expose] public section

namespace SSA.ExpressionReflection

open LexEquations

variable {S : Sig} {Γ Δ : Ctx S} {C : S.Ty} {F : Fragment}

namespace Table

/-- Each recorded input has at most one reply, interchangeable with
the pure call at every continuation of the distinguishing observer. -/
def Valid (t : Table Γ) (O : Observer F Γ C) : Prop :=
  t.Functional ∧ ∀ p x y, t p x y → O.Agrees (.pop p (reify _ x)) (reify _ y)

/-- Transport all recorded arguments and replies into a new context. -/
def push (t : Table Γ) (ρ : Ren Γ Δ) : Table Δ :=
  fun p x y => ∃ u v, t p u v ∧ move ρ _ u = x ∧ move ρ _ v = y

def Includes (t' : Table Δ) (t : Table Γ) (ρ : Ren Γ Δ) : Prop :=
  ∀ p x y, t p x y → t' p (move ρ _ x) (move ρ _ y)

/-- Extend a partial interpretation by a single call. -/
def add (t : Table Γ) (p : S.POp) (x : Data Γ (S.psrc p)) (y : Data Γ (S.ptrg p)) : Table Γ :=
  fun q u v => t q u v ∨ ∃ e : p = q, e ▸ x = u ∧ e ▸ y = v

end Table
end SSA.ExpressionReflection
