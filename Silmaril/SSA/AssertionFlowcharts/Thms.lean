module

public import Silmaril.SSA.AssertionFlowcharts.Defs
import Silmaril.Proofs.SSA.AssertionFlowcharts.Invariant

/-!
# Neel Krishnaswami's flowchart completeness question

See the [guide](README.md) for the precise version of C3 studied here.
-/

public section

namespace Silmaril.SSA.AssertionFlowcharts

open _root_.SSA Ref AssertionCompleteness

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W] {S : Sig}
    {I : Model N S W} {sg : Specs I} {e : EffAlg I}

/-- All C3 equations preserve silent return, even with arbitrary
intermediate terms, model-specific entailments and guarded simulation.
The hypotheses are exactly those of the pinned `Ref.Der.sound`. -/
theorem control_preserves_return
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 N W) (hW2 : NomSepAlg.W2 N W)
    (hsp : ∀ f, (sg.sp f).Valid (sg.fresh f))
    (hax : ∀ {Γ : Ctx S} {l : S.LTy} (L : LTyR I Γ l) (r s : RTm I Γ l .reg) (P : Assn I Γ),
      sg.ax L r s P → EqReg L r s P)
    {j : Judg I e} {d : Der sg e j} (h : ControlEq d) : PreservesReturn j :=
  Proofs.preserves (Der.sound hE hI hW1 hW2 hsp hax) h

theorem op_ne_ret {Γ : Ctx S} {l : S.LTy} (f : S.EOp) (v : Tm S .pure Γ (S.esrc f))
    (r : RTm I (S.etrg f :: Γ) l .reg) (γ : I.env Γ) (y : I.lab l) :
    (RTm.op f v r).den γ ≠ Tree.ret y :=
  Proofs.op_ne_ret f v r γ y

end Silmaril.SSA.AssertionFlowcharts
