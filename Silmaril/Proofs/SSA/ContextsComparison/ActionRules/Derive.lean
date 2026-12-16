module

public import Silmaril.SSA.ContextsComparison.ActionRules.Defs
public import Silmaril.SSA.ContextsComparison.UpTo.Thms
import Silmaril.Proofs.SSA.ContextsComparison.ActionRules.Closure

/-! # Deriving the two action equations from a single suffix typing -/

public section

namespace SSA.ContextsComparison.ActionRules.Proofs

open Nom Ref SSA.Std
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

local notation "T" => thr 𝔸
local notation "spec" => Specs.sp (specs 𝔸)
local notation "Der" => CDer (specs 𝔸) (eff 𝔸) (Laws 𝔸)

variable {Γ : Ctx sig} {k : sig.LTy} {L : LTyR (thr 𝔸).parts Γ k}
  {Q : Assn (model 𝔸) Γ} {F : CAssn (thr 𝔸) Γ} {f : SEOp}
  (v : Tm sig .pure Γ (sig.esrc f)) (e : Tm sig .pure Γ ((specs 𝔸).sp f).G)
  {r : CTm (thr 𝔸) (sig.etrg f :: Γ) k .reg} {ε : (eff 𝔸).E (sig.etrg f :: Γ)} {b : Bool}

private theorem premise :
    ((liftA T Q).star ((liftA T ((spec f).preAt v e)).star F)).Entails
      ((liftA T (Q.star ((spec f).preAt v e))).star .top) := by
  rw [liftA_star, star_assoc]
  exact star_mono (entails_refl _) (star_mono (entails_refl _) fun _ _ _ => trivial)

private theorem prefix_typed
    (h : Der (.reg .part L.wk r ((liftA T Q.wk).star ((liftA T ((spec f).postAt v e)).star F.wk)) ε)) :
    Der (.reg .part L (.op f v r) ((liftA T Q).star ((liftA T ((spec f).preAt v e)).star F))
      ((eff 𝔸).seq ((eff 𝔸).act f v) ε)) := by
  rw [star_left_comm] at h ⊢
  exact CDer.op (𝓔 := eff 𝔸) (L := L) (F := (liftA T Q).star F) (ε := ε) .part v e h

variable (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
include hd

/-- Exchange using only a partial suffix typing on the returned state,
the havoc footprint and any unused frame. -/
theorem exchange (nf : f ≠ SEOp.free)
    (h : Der (.reg .part L.wk r ((liftA T Q.wk).star ((liftA T ((spec f).postAt v e)).star F.wk)) ε)) :
    Der (.eqReg b L (CTm.havoc Q (.op f v r)) (.op f v (CTm.havoc Q.wk r))
      ((liftA T Q).star ((liftA T ((spec f).preAt v e)).star F))) := by
  have cl : CLaw.SubstClosed (eff 𝔸) (Laws 𝔸) := CLaw.substClosed subst_closed
  have hr := UpTo.typing cl (Q := Q.wk (A := sig.etrg f)) (fun γ => hd γ.1) h
  exact .law' (.ax (.exchange e r nf hd (premise v e)))
    (UpTo.typing cl hd (prefix_typed v e h)) (prefix_typed v e hr)

/-- Repeated havoc absorbs across every standard primitive, including free. -/
theorem absorb
    (h : Der (.reg .part L.wk r ((liftA T Q.wk).star ((liftA T ((spec f).postAt v e)).star F.wk)) ε)) :
    Der (.eqReg b L (CTm.havoc Q (.op f v (CTm.havoc Q.wk r))) (.op f v (CTm.havoc Q.wk r))
      ((liftA T Q).star ((liftA T ((spec f).preAt v e)).star F))) := by
  have cl : CLaw.SubstClosed (eff 𝔸) (Laws 𝔸) := CLaw.substClosed subst_closed
  have hh := UpTo.typing cl (Q := Q.wk (A := sig.etrg f)) (fun γ => hd γ.1) h
  have hr := prefix_typed v e hh
  exact .law' (.ax (.absorb e r hd (premise v e))) (UpTo.typing cl hd hr) hr

/-- §4.11. If the suffix ignores Q at the operation postcondition,
so does the prefixed region at the precondition. This works even for free. -/
theorem ignores_op
    (h : Der (.reg .part L.wk r ((liftA T Q.wk).star ((liftA T ((spec f).postAt v e)).star F.wk)) ε))
    (ig : Der (.eqReg b L.wk r (CTm.havoc Q.wk r)
      ((liftA T Q.wk).star ((liftA T ((spec f).postAt v e)).star F.wk)))) :
    Der (.eqReg b L (.op f v r) (CTm.havoc Q (.op f v r))
      ((liftA T Q).star ((liftA T ((spec f).preAt v e)).star F))) := by
  rw [star_left_comm] at ig
  have eq := CDer.congOp (Sg := specs 𝔸) (L := L) (F := (liftA T Q).star F) v e ig
  rw [star_left_comm] at eq
  exact .transReg eq (.symmReg (.transReg (UpTo.congruence (CLaw.substClosed subst_closed) hd eq)
    (absorb v e hd h)))

end SSA.ContextsComparison.ActionRules.Proofs
