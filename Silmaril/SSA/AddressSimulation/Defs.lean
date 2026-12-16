module

public import Silmaril.SSA.ResetSimulation.Cell.Thms
public import Silmaril.SSA.RuleCorrespondence.Reset

/-! A change of loop invariant for M9 of Neel Krishnaswami's λ_lab,
theory §5.5. Rule restrictions for an address argument. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.AddressSimulation

open Ref

/-- A sufficient rule restriction for weakening and stoup substitution,
including when the loop argument contains names. -/
abbrev WithoutReplaceInv (c : BaseStructure.Rule) : Prop := c ≠ .replace ∧ c ≠ .roInv

end SSA.AddressSimulation
