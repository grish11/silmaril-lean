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

open Ref AssertionCompleteness

variable {sg : Specs I} {e : EffAlg I}

/-- Chains of C3 equations and instances of the pinned discard rule.
Every certificate carries an ordinary derivation. No new axiom or
extensionality rule is involved. -/
inductive WithDiscard : {j : Judg I e} → Der sg e j → Prop
  | control {j} {d : Der sg e j} : ControlEq d → WithDiscard d
  | discard {Γ l L A P Q c ε₀ ε ε' r dt ro d1 d2} :
      WithDiscard (@Der.discard _ _ _ _ _ _ I sg e Γ l L A P Q c ε₀ ε ε' r dt ro d1 d2)
  | symm {Γ l L P r s d} : WithDiscard d →
      WithDiscard (@Der.symmReg _ _ _ _ _ _ I sg e Γ l L P r s d)
  | trans {Γ l L P r s t d1 d2} : WithDiscard d1 → WithDiscard d2 →
      WithDiscard (@Der.transReg _ _ _ _ _ _ I sg e Γ l L P r s t d1 d2)

/-- The input and exit assertions belong to the pinned model. -/
def Repaired (sg : Specs I) (e : EffAlg I) (L : LTyR I Γ l)
    (r s : RTm I Γ l .reg) (P : Assn I Γ) : Prop :=
  ∃ d : Der sg e (.eqReg L r s P), WithDiscard d

/-- A total read-only typing whose exit assertion determines the
result by a pure expression. No equality of regions is assumed. -/
def ReturnsValue (sg : Specs I) (e : EffAlg I) {A : S.Ty} (r : RTm I Γ (.arr A) .reg)
    (P : Assn I Γ) (v : Tm S .pure Γ A) : Prop :=
  ∃ (Q : Assn I (A :: Γ)) (ε : e.E Γ),
    Der sg e (.reg .tot (.arr A Q .one) r P ε) ∧ e.pred .ro ε ∧ Q.Entails (.eqTop v)

end Silmaril.SSA.AssertionFlowcharts
