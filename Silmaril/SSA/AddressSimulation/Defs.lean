module

public import Silmaril.SSA.ResourceLaws.Loop.Thms
public import Silmaril.SSA.RuleCorrespondence.Reset

/-! A change of loop invariant for M9 of Neel Krishnaswami's λ_lab,
theory §5.5. New terms in the original syntax. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.AddressSimulation

open Ref

/-- A sufficient rule restriction for weakening and stoup substitution,
including when the loop argument contains names. -/
abbrev WithoutReplaceInv (c : BaseStructure.Rule) : Prop := c ≠ .replace ∧ c ≠ .roInv

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
  {S : Sig} {I : Model N S W} {Γ : Ctx S} {k : S.LTy} {A : S.Ty}

/-- The second loop owns only the remainder on entry. -/
def rest (P : Assn I (A :: Γ)) : LTyR I Γ (.arr A) := .arr A P Fx.none

/-- Remove the part, then continue at the same argument. -/
def erase (Q : Assn I (A :: Γ)) (u : RTm I Γ k (.lab (.arr A))) : RTm I Γ k (.lab (.arr A)) :=
  .lam (.exhale .unit Q.wk (RTm.app u.wk (.var .z)).wk)

/-- Restore the part by an arbitrary compatible nominal refill. -/
def refill (Q : Assn I (A :: Γ)) (u : RTm I Γ k (.lab (.arr A))) : RTm I Γ k (.lab (.arr A)) :=
  .lam (.inhale .unit Q.wk (RTm.app u.wk (.var .z)).wk)

/-- Remove the part on the recursive exit. Leave the exterior exits alone. -/
def onReturn (Q : Assn I (A :: Γ)) (t : RTm I Γ (.prod k (.arr A)) (.lab (.arr A))) :
    RTm I Γ (.prod k (.arr A)) (.lab (.arr A)) :=
  t.ssubst (.pair (.fst .stoup) (erase Q (.snd .stoup)))

end SSA.AddressSimulation
