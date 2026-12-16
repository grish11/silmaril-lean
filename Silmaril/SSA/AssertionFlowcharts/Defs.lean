module

public import Silmaril.SSA.AssertionCompleteness.Thms

/-!
# Neel Krishnaswami's C3 and silent returns

New observations of the trees in the pinned *ssa-v2* assertion
calculus. See the [guide](README.md) for the conjecture and its scope.
-/

@[expose] public section

namespace Silmaril.SSA.AssertionFlowcharts

open _root_.SSA

/-- Equality of the partial function that returns an exit *before*
any action node. Both a node and silent divergence have empty graph. -/
def SameReturn {Act : Type} {R : Act → Type} {X : Type} (t u : Tree R X) : Prop :=
  ∀ x, t = Tree.ret x ↔ u = Tree.ret x

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W] {S : Sig}
    {I : Ref.Model N S W} {Γ : Ctx S} {l k : S.LTy}

/-- Only environments with a possible owned state constrain the observation. -/
def RegionReturn (r s : Ref.RTm I Γ l .reg) (P : Ref.Assn I Γ) : Prop :=
  ∀ γ w, w ∈ P.sat γ → SameReturn (r.den γ) (s.den γ)

def LabelReturn (t u : Ref.RTm I Γ l (.lab k)) (M : Ref.LTyR I Γ k) : Prop :=
  ∀ γ x w, w ∈ M.at γ x → SameReturn (t.den γ x) (u.den γ x)

/-- Observe just equations, in the two sorts of the pinned system. -/
def PreservesReturn {e : Ref.EffAlg I} : Ref.Judg I e → Prop
  | .eqReg _ r s P => RegionReturn r s P
  | .eqLab _ t u M => LabelReturn t u M
  | .reg .. | .lab .. => True

end Silmaril.SSA.AssertionFlowcharts
