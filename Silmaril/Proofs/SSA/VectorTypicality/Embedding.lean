module

public import Silmaril.SSA.VectorTypicality.Rules.Defs

/- New proofs for Neel Krishnaswami’s ssa-v2, §§4.10 and 6.4 of lab-assertions.md.
   See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.VectorTypicality

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A : sig.Ty}

/-- The extended specification preserves every original derivation,
including effects, total typings and equations at general label types. -/
theorem Proofs.embed {j : Judg (model N) (effects N)} (h : Der (specs N) (effects N) j) :
    Der (vectorSpecs N) (effects N) j := by
  induction h with
  | stoup => exact .stoup
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | pair _ _ ih ih' => exact .pair ih ih'
  | top => exact .top
  | lam _ ih => exact .lam ih
  | fix _ _ ih ih' => exact .fix ih ih'
  | sletLab _ _ ih ih' => exact .sletLab ih ih'
  | subLab _ hM ih => exact .subLab ih hM
  | narrowLab _ hL ih => exact .narrowLab ih hL
  | meet _ _ ih ih' => exact .meet ih ih'
  | exLab _ ih => exact .exLab ih
  | frameLab _ F ih => exact .frameLab ih F
  | eqEffectLab _ hM _ _ ih ihe ih' => exact .eqEffectLab ih hM ihe ih'
  | thenLab _ φ ih => exact .thenLab ih φ
  | forgetLab _ ih => exact .forgetLab ih
  | fixTotal ρ hρ hwf _ _ ih ih' => exact .fixTotal ρ hρ hwf ih ih'
  | app _ v hφ ih => exact .app ih v hφ
  | let_ _ ih => exact .let_ ih
  | letpair _ ih => exact .letpair ih
  | op v e _ ih => exact .op (Sg := vectorSpecs N) v e ih
  | opFresh v e hf _ ih => exact .opFresh (Sg := vectorSpecs N) v e hf ih
  | case _ _ ih ih' => exact .case ih ih'
  | abort v => exact .abort v
  | sletReg _ _ ih ih' => exact .sletReg ih ih'
  | conseq _ hP ih => exact .conseq ih hP
  | narrowReg _ hL ih => exact .narrowReg ih hL
  | or _ _ ih ih' => exact .or ih ih'
  | exReg _ ih => exact .exReg ih
  | bot => exact .bot
  | frameReg _ F ih => exact .frameReg ih F
  | inhale _ ih => exact .inhale ih
  | exhale e hdet _ ih => exact .exhale e hdet ih
  | observe e hfun _ ih => exact .observe e hfun ih
  | new _ ih => exact .new ih
  | par _ _ t₁ t₂ _ ih₁ ih₂ ih => exact .par ih₁ ih₂ t₁ t₂ ih
  | subEffectReg _ hle ih => exact .subEffectReg ih hle
  | eqEffectReg _ _ _ ih ihe ih' => exact .eqEffectReg ih ihe ih'
  | thenReg _ δ ih => exact .thenReg ih δ
  | roInv _ hro F' F δ ih => exact .roInv ih hro F' F δ
  | forgetReg _ ih => exact .forgetReg ih
  | inhaleTotal hav _ ih => exact .inhaleTotal hav ih
  | refillTotal e hdet hroom _ ih => exact .refillTotal e hdet hroom ih
  | newInhaleTotal hav _ ih => exact .newInhaleTotal hav ih
  | reflReg _ ih => exact .reflReg ih
  | symmReg _ ih => exact .symmReg ih
  | transReg _ _ ih ih' => exact .transReg ih ih'
  | conseqEq _ hP ih => exact .conseqEq ih hP
  | narrowEq _ hL ih => exact .narrowEq ih hL
  | orEq _ _ ih ih' => exact .orEq ih ih'
  | exEq _ ih => exact .exEq ih
  | botEq r r' => exact .botEq r r'
  | frameEq _ F ih => exact .frameEq ih F
  | effEq _ hL ih => exact .effEq ih hL
  | reflLab _ ih => exact .reflLab ih
  | symmLab _ ih => exact .symmLab ih
  | transLab _ _ ih ih' => exact .transLab ih ih'
  | subEq _ hM ih => exact .subEq ih hM
  | narrowEqLab _ hL ih => exact .narrowEqLab ih hL
  | frameEqLab _ F ih => exact .frameEqLab ih F
  | effEqLab _ hL hM ih => exact .effEqLab ih hL hM
  | congFst _ ih => exact .congFst ih
  | congSnd _ ih => exact .congSnd ih
  | congPair _ _ ih ih' => exact .congPair ih ih'
  | congLam _ ih => exact .congLam ih
  | congFix _ _ ih ih' => exact .congFix ih ih'
  | congSletLab _ _ ih ih' => exact .congSletLab ih ih'
  | congApp _ hv ih => exact .congApp ih hv
  | congLet hv _ ih => exact .congLet hv ih
  | congLetpair hv _ ih => exact .congLetpair hv ih
  | congOp e hv _ ih => exact .congOp (Sg := vectorSpecs N) e hv ih
  | congCase hv _ _ ih ih' => exact .congCase hv ih ih'
  | congSletReg _ _ ih ih' => exact .congSletReg ih ih'
  | congInhale _ ih => exact .congInhale ih
  | congExhale e hdet _ ih => exact .congExhale e hdet ih
  | congObserve e hfun _ ih => exact .congObserve e hfun ih
  | congNew _ ih => exact .congNew ih
  | andBeta1 _ _ ih ih' => exact .andBeta1 ih ih'
  | andBeta2 _ _ ih ih' => exact .andBeta2 ih ih'
  | andEta _ _ ih ih' => exact .andEta ih ih'
  | topEta _ _ ih ih' => exact .topEta ih ih'
  | arrEta _ _ ih ih' => exact .arrEta ih ih'
  | stoupBetaLab _ _ ih ih' => exact .stoupBetaLab ih ih'
  | arrBeta _ _ ih ih' => exact .arrBeta ih ih'
  | letBeta _ _ ih ih' => exact .letBeta ih ih'
  | prodBeta _ _ ih ih' => exact .prodBeta ih ih'
  | prodEta _ _ ih ih' => exact .prodEta ih ih'
  | sumBetaL _ _ ih ih' => exact .sumBetaL ih ih'
  | sumBetaR _ _ ih ih' => exact .sumBetaR ih ih'
  | sumEta _ _ ih ih' => exact .sumEta ih ih'
  | stoupBetaReg _ _ ih ih' => exact .stoupBetaReg ih ih'
  | zeroEta u _ _ ih ih' => exact .zeroEta u ih ih'
  | rewrite r hvw _ _ ih ih' => exact .rewrite r hvw ih ih'
  | fixBeta _ _ ih ih' => exact .fixBeta ih ih'
  | fixNat _ _ ih ih' => exact .fixNat ih ih'
  | fixDiag _ _ ih ih' => exact .fixDiag ih ih'
  | fixUnique ρ hρ hwf _ _ _ iht ihf ihu => exact .fixUnique ρ hρ hwf iht ihf ihu
  | observeLaw e r hfun hR _ _ ih ih' => exact .observeLaw e r hfun hR ih ih'
  | exhaleWeaken e r hPP' hdet _ _ ih ih' => exact .exhaleWeaken e r hPP' hdet ih ih'
  | exhaleInhale r hsex _ _ ih ih' => exact .exhaleInhale r hsex ih ih'
  | newDiscard r _ _ ih ih' => exact .newDiscard r ih ih'
  | inhaleInhale _ _ ih ih' => exact .inhaleInhale ih ih'
  | exhaleExhale hdP hdQ _ _ ih ih' => exact .exhaleExhale hdP hdQ ih ih'
  | newCommOp _ _ ih ih' => exact .newCommOp ih ih'
  | newCommInhale _ _ ih ih' => exact .newCommInhale ih ih'
  | newCommExhale _ _ ih ih' => exact .newCommExhale ih ih'
  | newCommObserve _ _ ih ih' => exact .newCommObserve ih ih'
  | newCommNew _ _ ih ih' => exact .newCommNew ih ih'
  | ghostAssnInhale r hPP' _ ih => exact .ghostAssnInhale (ε' := Fx.one) r hPP' ih
  | ghostAssnExhale r hPP' _ ih => exact .ghostAssnExhale (ε' := Fx.one) r hPP' ih
  | ghostAssnObserve r hPP' _ ih => exact .ghostAssnObserve (ε' := Fx.one) r hPP' ih
  | inhaleExhale r hav hprec _ _ ih ih' => exact .inhaleExhale r hav hprec ih ih'
  | newInhaleExhale r hav hprec _ _ ih ih' => exact .newInhaleExhale r hav hprec ih ih'
  | newInhale r hsurj _ _ ih ih' => exact .newInhale r hsurj ih ih'
  | havocIdem hprec _ _ ih ih' => exact .havocIdem hprec ih ih'
  | havocAbsorb hQQ hprec _ _ ih ih' => exact .havocAbsorb hQQ hprec ih ih'
  | ax σ F hax => exact hax.elim
  | discard r _ hro _ _ ihc ih ih' => exact .discard r ihc hro ih ih'
  | duplicate r _ hro _ _ ihc ih ih' => exact .duplicate r ihc hro ih ih'
  | commuteRo r _ hro₁ _ hro₂ _ _ ih₁ ih₂ ih ih' => exact .commuteRo r ih₁ hro₁ ih₂ hro₂ ih ih'
  | det _ hnb _ hdet _ ih ih' ihref => exact .det ih hnb ih' hdet ihref
  | replace r _ hnb hP hnc hsurj _ _ ihc ih ih' => exact .replace r ihc hnb hP hnc hsurj ih ih'
  | fixSim hside _ _ _ _ _ _ iht iht' ihh ih1 ih2 ihsim => exact .fixSim hside iht iht' ihh ih1 ih2 ihsim

end SSA.VectorTypicality
