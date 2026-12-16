module

public import Silmaril.SSA.ExpressionReflection.Selection.Defs
import Silmaril.Proofs.SSA.ExpressionReflection.Selection

/-! Keep a distinction while assigning constructor data to an arbitrary pure value. -/

public section

namespace SSA.ExpressionReflection

open LexEquations Tm Observer

variable {S : Sig} {Γ Δ : Ctx S} {A B C : S.Ty} {F : Fragment}
  {O : Observer F Γ C} {a b : Tm S .imp Γ C}

theorem extends_id (O : Observer F Γ C) : O.Extends O (Ren.id Γ) :=
  Proofs.extends_id O

theorem agrees_trans {u v w : Tm S .pure Γ A} (h : O.Agrees u v) (g : O.Agrees v w) :
    O.Agrees u w :=
  Proofs.agrees_trans h g

theorem agrees_pair {u v : Tm S .pure Γ A} {w z : Tm S .pure Γ B}
    (h : O.Agrees u v) (g : O.Agrees w z) : O.Agrees (.pair u w) (.pair v z) :=
  Proofs.agrees_pair h g

theorem distinct_possible (h : O.Distinct a b) : Possible Γ :=
  Proofs.distinct_possible h

/-- Choose constructor data for a value along a path that preserves the
distinction. Agreements made earlier in that path remain valid. -/
theorem select_data (h : O.Distinct a b) (v : Tm S .pure Γ A) :
    ∃ (Δ : Ctx S) (ρ : Ren Γ Δ) (P : Observer F Δ C) (d : Data Δ A),
      P.Extends O ρ ∧ P.Distinct (a.ren ρ) (b.ren ρ) ∧ P.Agrees (v.ren ρ) (reify A d) :=
  Proofs.select_data h v

end SSA.ExpressionReflection
