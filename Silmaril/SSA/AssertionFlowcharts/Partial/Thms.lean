module

public import Silmaril.SSA.AssertionFlowcharts.Partial.Defs
import Silmaril.Proofs.SSA.AssertionFlowcharts.Partial.Reduce

/-!
# Reduction of unconditional C3 over all partial interpretations

These new results use Neel Krishnaswami's rules for nested fixes,
record labels and arbitrary terms, with no restriction on the effect algebra.
-/

public section

namespace Silmaril.SSA.AssertionFlowcharts.Partial

open _root_.SSA Ref Nom AssertionCompleteness PureLoop

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
    {S : Sig} (I : Model N S W) {Γ : Ctx S} {l : S.LTy} {k : S.CTy} {r s : Reg S Γ l}

theorem fault_step (f : S.EOp) (a : I.ty (S.esrc f)) (h : S.etrg f = .unit) (w : W) :
    (faulting I).mach.step ⟨f, a⟩ w = none :=
  Proofs.fault_step I f a h w

/-- Trees of real syntax depend on values and pure instructions.
Changing the step relation changes the machine's outcomes. -/
theorem tree_eq (t : LTm S Γ l k) (γ : I.env Γ) :
    (realize (faulting I) t).den γ = (realize I t).den γ :=
  Proofs.tree_eq I t γ

/-- One interpretation suffices to exclude action nodes wherever
its precondition is satisfiable. The postcondition is unrestricted in form. -/
theorem forced {L : LTyR (faulting I) Γ l} {P : Assn (faulting I) Γ}
    (hr : unitActions r) (hs : unitActions s)
    (h : EqReg L (realize (faulting I) r) (realize (faulting I) s) P)
    (γ : I.env Γ) (hp : (P.sat γ).Nonempty) :
    Leaf ((realize I r).den γ) ∧ (realize I r).den γ = (realize I s).den γ :=
  Proofs.forced I hr hs h γ hp

/-- Exact characterization with trivial input and exit assertions. -/
theorem valid_iff (hr : unitActions r) (hs : unitActions s) :
    (∀ i, (language S).Valid i () r s ()) ↔
    ∀ (i : Interpretation S) (γ : i.model.env Γ),
      Leaf ((realize i.model r).den γ) ∧ (realize i.model r).den γ = (realize i.model s).den γ :=
  Proofs.valid_iff hr hs

theorem cut_pure (t : LTm S Γ l k) : Pure (cut t) := Proofs.cut_pure t

theorem cut_eq {γ : I.env Γ} (h : Leaf ((realize I r).den γ)) :
    (realize I (cut r)).den γ = (realize I r).den γ :=
  Proofs.cut_eq I h

variable {I} {L : LTyR I Γ l} {P : Assn I Γ} (sg : Specs I) (e : EffAlg I)

/-- Derive removal of unreachable instructions using only C3 rules,
even in a fixed model with arbitrary action arities. -/
theorem cut_control (ht : TypReg L (realize I r) P)
    (h : ∀ γ, (P.sat γ).Nonempty → Leaf ((realize I r).den γ)) :
    Control sg e L (realize I r) (realize I (cut r)) P :=
  Proofs.erase_control ht h

theorem control_iff (h : EqReg L (realize I r) (realize I s) P)
    (hr : ∀ γ, (P.sat γ).Nonempty → Leaf ((realize I r).den γ))
    (hs : ∀ γ, (P.sat γ).Nonempty → Leaf ((realize I s).den γ)) :
    Control sg e L (realize I r) (realize I s) P ↔
    Control sg e L (realize I (cut r)) (realize I (cut s)) P :=
  Proofs.reduce_control h hr hs

theorem universal_cut (hr : unitActions r) (hs : unitActions s)
    (h : ∀ i, (language S).Valid i () r s ()) :
    ∀ i, (language S).Valid i () (cut r) (cut s) () :=
  Proofs.universal_cut hr hs h

/-- With unrestricted assertions and all partial interpretations, C3
is equivalent to the corresponding problem for syntactically pure
programs. Neither direction needs to flatten control graphs. -/
theorem C3At_iff_pure (i : Interpretation S) (sp : Specs i.model) (eff : EffAlg i.model) :
    (language S).C3At Γ l i sp eff ↔ PureC3At Γ l i sp eff :=
  Proofs.c3_iff i sp eff

theorem C3_iff_pure (i : Interpretation S) (sp : Specs i.model) (eff : EffAlg i.model) :
    (language S).C3 i sp eff ↔ ∀ Γ l, PureC3At Γ l i sp eff :=
  forall_congr' fun _ => forall_congr' fun _ => C3At_iff_pure i sp eff

end Silmaril.SSA.AssertionFlowcharts.Partial
