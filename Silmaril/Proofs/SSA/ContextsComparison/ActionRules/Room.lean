module

public import Silmaril.SSA.ContextsComparison.Motion.Defs
public import Silmaril.SSA.SeparationComparison.Havoc.Thms

/-! # Comparing the owned-part and whole-step no-free conditions -/

public section

namespace SSA.ContextsComparison.ActionRules.Proofs

open Nom SepAlg Machine

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {a : S.Act}

/-- For a persistent primitive the two no-free conditions agree.
A framed step on a fault-free part projects to the empty frame. -/
theorem noFree_iff (hW : NomSepAlg.W1 𝔸 W) (ha : M.PersAct a) :
    Motion.NoFree M a ↔ SeparationComparison.NoRelease M a := by
  constructor
  · intro h w B x w' s
    obtain ⟨O, _, st, _⟩ := Machine.step_op_iff.1 s
    exact h w emp w B x w' w' (st ▸ Option.some_ne_none _) (join_emp _) s (join_emp _)
  · intro nr h g w B x w' h' ok j s j'
    obtain ⟨O, y, act, hy, sy, da, dw, e⟩ := Machine.step_op_iff.1 s
    obtain ⟨O', act', hy'⟩ := ha.move ok j act hy sy da dw j' (join_emp h) (join_emp h')
      (by rw [NomSepAlg.supp_emp]; exact Finset.disjoint_empty_right _)
    apply nr (B := B) (x := x)
    refine Machine.step_op_iff.2 ⟨O', y, act', hy', ?_, da, ?_, e⟩
    · rw [supp_prod, hW _ _ _ j'] at sy
      rw [hW _ _ _ j] at dw
      rw [supp_prod]
      fin_names
    · rw [hW _ _ _ j] at dw
      exact dw.mono_right Finset.subset_union_left

end SSA.ContextsComparison.ActionRules.Proofs
