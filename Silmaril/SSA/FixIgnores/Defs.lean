module

public import Silmaril.SSA.Krishnaswami.Ref.GhostLaws.Thms
public import Silmaril.SSA.Krishnaswami.Ref.Sim.Thms
public import Silmaril.SSA.Krishnaswami.Ref.Judge.Defs
public import Silmaril.SSA.Krishnaswami.Ref.RulesTotal.Thms

/-! # Neel Krishnaswami’s havoc of the stoup

Base calculus §4.9 and theory §5.5 (M9). These are terms of the
original refined calculus, with the assertion open in the loop argument.
See NOTICES/KrishnaswamiSSA for the source and attribution.
-/

@[expose] public section

namespace Silmaril.SSA.FixIgnores

open _root_.SSA SSA.Nom SSA.SepAlg SSA.Ref
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l k : S.LTy} {A : S.Ty}

/-- Precision in the unit-witness formulation of the base exhale rule. -/
def Precise (Q : Assn I Γ) : Prop :=
  ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate

/-- Loop invariant with label effects forgotten, as in an equality judgement. -/
def inv (P Q : Assn I (A :: Γ)) : LTyR I Γ (.arr A) := .arr A (P.star Q) Fx.none

/-- Enter the label at the same argument after exhaling and refilling Q. -/
def hv (Q : Assn I (A :: Γ)) (t : RTm I Γ l (.lab (.arr A))) : RTm I Γ l (.lab (.arr A)) :=
  .lam (RTm.havoc Q (.app t.wk (.var .z)))

/-- Total change of loop state on the separated invariant. -/
def entry (Q : Assn I (A :: Γ)) : RTm I Γ (.arr A) (.lab (.arr A)) := hv Q .stoup

/-- The term t_Q in the premise. Only recursive jumps go through havoc. -/
def onBack (Q : Assn I (A :: Γ)) (t : RTm I Γ (.prod k (.arr A)) (.lab (.arr A))) :
    RTm I Γ (.prod k (.arr A)) (.lab (.arr A)) :=
  t.ssubst (.pair (.fst .stoup) (hv Q (.snd .stoup)))

end Silmaril.SSA.FixIgnores
