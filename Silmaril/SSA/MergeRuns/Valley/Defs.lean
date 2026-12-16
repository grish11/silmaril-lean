module

public import Silmaril.SSA.MergeRuns.Standard.Thms

/-! The test from Neel Krishnaswami's *ssa-v2*, `notes/lab-assertions-par.md`
§7.6. These are standard-model action trees. See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section
namespace SSA.MergeRuns
open SSA.Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- Exhale the cell without constraining its contents, then inhale the required value. -/
noncomputable def refillCell (l : 𝔸) (v : Val 𝔸) : (model 𝔸).T PUnit :=
  (exhaleAnyT l).bind fun _ => inhalePtT l v

/-- The source test of `l ↦ 0`: inhale the cell, then exhale that exact assertion. -/
noncomputable def testCell (l : 𝔸) : (model 𝔸).T PUnit :=
  (inhalePtT l (.num 0)).bind fun _ => (model 𝔸).exhale .unit (ptF l (.num 0))

end SSA.MergeRuns
