module

public import Silmaril.SSA.ExpressionReflection.Calls.Defs
import Silmaril.Proofs.SSA.ExpressionReflection.Calls

/-! Pure instruction tables and constructor replies after sequences. -/

public section

namespace SSA.ExpressionReflection

open LexEquations Tm Observer

variable {S : Sig} {Γ Δ : Ctx S} {A C : S.Ty} {F : Fragment} {M : Model S}
  {O : Observer F Γ C} {P : Observer F Δ C} {ρ : Ren Γ Δ} {t : Table Γ} {s : Table Δ}

theorem move_id (A : S.Ty) (x : Data Γ A) : move (Ren.id Γ) A x = x :=
  Proofs.move_id A x

theorem push_valid (h : t.Valid O) (e : P.Extends O ρ) : (t.push ρ).Valid P :=
  Proofs.push_valid h e

theorem push_includes (t : Table Γ) (ρ : Ren Γ Δ) : (t.push ρ).Includes t ρ :=
  Proofs.push_includes t ρ

/-- Every interpretation of the extended table restricts to an
interpretation of the earlier one with the same atom names. -/
theorem restrict_names (e : P.Extends O ρ) (u : s.Includes t ρ) (r : Realizes M s) :
    ∃ n : Realizes M t, n.name = Naming.pre r.name ρ :=
  Proofs.restrict_names e u r

/-- Reuse a previous answer, or select a new one in an extended
context. Both the observation and the partial interpretation survive. -/
theorem answer {a b : Tm S .imp Γ C} (h : O.Distinct a b) (k : t.Valid O)
    (p : S.POp) (x : Data Γ (S.psrc p)) :
    ∃ (Δ : Ctx S) (ρ : Ren Γ Δ) (P : Observer F Δ C) (s : Table Δ) (y : Data Δ (S.ptrg p)),
      P.Extends O ρ ∧ P.Distinct (a.ren ρ) (b.ren ρ) ∧ s.Includes t ρ ∧ s.Valid P ∧
        s p (move ρ _ x) y :=
  Proofs.answer h k p x

/-- If two continuations of the same computation are distinguished,
some constructor reply preserves the distinction. -/
theorem reply (v : Tm S .imp Γ A) (a b : Tm S .imp (A :: Γ) C)
    (h : O.Distinct (.let_ v a) (.let_ v b)) :
    ∃ (Δ : Ctx S) (ρ : Ren Γ Δ) (P : Observer F Δ C) (y : Data Δ A),
      P.Extends O ρ ∧ P.Distinct (a.subst ((Subst.ofRen ρ).cons (reify A y)))
        (b.subst ((Subst.ofRen ρ).cons (reify A y))) :=
  Proofs.reply v a b h

end SSA.ExpressionReflection
