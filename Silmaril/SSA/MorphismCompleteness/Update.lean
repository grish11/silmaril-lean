module

public import Silmaril.SSA.MorphismCompleteness.BackEdge

/-!
# Pure data changes on an infinite back edge

A test of Neel Krishnaswami's C3 in *ssa-v2* §6.4.
See `NOTICES/KrishnaswamiSSA` for the source and attribution.
-/

@[expose] public section

namespace Silmaril.SSA.MorphismCompleteness.Grades

open _root_.SSA

variable {S : Sig} {Γ : Ctx S} {l : S.LTy} {A : S.Ty}

/-- A silent transition. The environment is fixed and the payload changes. -/
def update (f : Tm S .pure (A :: Γ) A) (v : Tm S .pure Γ A) : Reg S Γ l :=
  .app (.fix .stoup (.lam (.app (.snd .stoup) f))) v

/-- The payload after finitely many rounds, still in the original context. -/
def after (f : Tm S .pure (A :: Γ) A) (v : Tm S .pure Γ A) : ℕ → Tm S .pure Γ A
  | 0 => v
  | n + 1 => f.subst₁ (after f v n)

end Silmaril.SSA.MorphismCompleteness.Grades
