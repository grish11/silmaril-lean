module

public import Silmaril.SSA.AssertionCompleteness.Thms
public import Silmaril.SSA.MorphismCompleteness.Defs

/-!
# Testing typicality with two independently typable programs

A new reduction for Neel Krishnaswami's C1. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace Silmaril.SSA.MorphismCompleteness.Entailments

open _root_.SSA Ref
open AssertionCompleteness (neg)

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
    {S : Sig} {I : Model N S W} {Γ : Ctx S}

abbrev Tag (S : Sig) : S.Ty := .sum .unit .unit

/-- The left input is always admitted. The right input witnesses a
failure of the candidate entailment. -/
def probe (P Q : Assn I Γ) : Assn I (Tag S :: Γ) :=
  (Assn.eq (.var .z) (.inl .unit)).or (P.and (neg Q)).wk

/-- Return the input or always return left. Neither term performs an action. -/
def jump (S : Sig) (Γ : Ctx S) (input : Bool) : Reg S (Tag S :: Γ) (.arr (Tag S)) :=
  .app .stoup (if input then .var .z else .inl .unit)

end Silmaril.SSA.MorphismCompleteness.Entailments
