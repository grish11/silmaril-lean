module

public import Silmaril.SSA.RefinedConcurrent.Defs

/-!
# Pure facts at a fork

Extends Neel Krishnaswami's *ssa-v2*, §6.1 of `notes/concurrent/theorems.md`.
See `NOTICES/KrishnaswamiSSA` and `docs/projects/compilers/ssa-refined-concurrent.md`.
-/

public section

namespace SSA.RefinedConcurrent.Proofs

open Nom SepAlg Ref
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ Δ : Ctx S} {l k : S.LTy} {P : S.CTy}

variable {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T} {L : LTyR T.parts Γ l}
  {share eqfx : Bool} {μ : Mode} {U V : CAssn T Γ} {r : CTm T Γ l .reg} {ε δ : 𝓔.E Γ}

/-- Apply any inherited rule to revised premises. -/
theorem inherit_step {c : CRule} {j : CJudg T 𝓔}
    (st : CStep Sg 𝓔 Ax (Updated Sg 𝓔 Ax share eqfx) c j) (hc : inherited eqfx c) :
    Updated Sg 𝓔 Ax share eqfx j :=
  .step hc st (fun _ h => h)

theorem consequence (h : Updated Sg 𝓔 Ax share eqfx (.reg μ L r U ε)) (hu : V.Entails U) :
    Updated Sg 𝓔 Ax share eqfx (.reg μ L r V ε) :=
  inherit_step (.conseq _ h hu) rfl

theorem sub_effect (h : Updated Sg 𝓔 Ax share eqfx (.reg μ L r U ε)) (hu : 𝓔.le U ε δ) :
    Updated Sg 𝓔 Ax share eqfx (.reg μ L r U δ) :=
  inherit_step (.subEffectReg _ h hu) rfl

theorem ceil_pure (U : CAssn T Γ) : (ceil U).IsPure :=
  fun _ _ _ h => h

theorem ceil_universal (hp : V.IsPure) : (ceil U).Entails V ↔ U.Entails V :=
  ⟨fun h γ w hw => h γ ⟨w, hw⟩, fun h γ w ⟨z, hz⟩ => hp γ z w (h γ hz)⟩

theorem ceil_subst (U : CAssn T Γ) (σ : Subst Γ Δ) : (ceil U).substS σ = ceil (U.substS σ) :=
  rfl

variable {B Q : FmlIn T Γ} {F Φ : CAssn T Γ} {φ : Fx} {b : Bool}
  {c c' : CTm T Γ (.arr .unit) .reg} {p p' : CTm T (.base T.tid :: Γ) l .reg} {εc : 𝓔.E Γ}

theorem child_pure (hp : Φ.IsPure) (he : (B.assn.star F).Entails Φ) :
    (child true B Q F).Entails ((child false B Q F).and Φ) :=
  fun γ _ hw => ⟨hw.1, (ceil_universal hp).2 he γ hw.2⟩

/-- Krishnaswami's fork rule with a chosen pure consequence. -/
theorem fork_pure (hp : Φ.IsPure) (he : (B.assn.star F).Entails Φ)
    (hB : ∀ γ, ((B.assn.star F).sat γ).Nonempty → Precise T.sem (B.at γ))
    (hc : Updated Sg 𝓔 Ax true eqfx (.reg .part (.arr .unit ((obsAny T (.unit :: Γ)).star Q.wk.assn) φ)
      c ((child false B Q F).and Φ) εc))
    (hr : Updated Sg 𝓔 Ax true eqfx (.reg .part L.wk p ((handle (.var .z) Q.wk).star F.wk) (𝓔.wk ε))) :
    Updated Sg 𝓔 Ax true eqfx (.reg .part L (.fork B Q c p) (B.assn.star F) (𝓔.seq 𝓔.fork (𝓔.par εc ε))) :=
  .fork hB (consequence hc (child_pure hp he)) hr

/-- Krishnaswami's total rule retains the no-held check and the exact exit lockset. -/
theorem forkTotal_pure (hp : Φ.IsPure) (he : (B.assn.star F).Entails Φ)
    (hB : ∀ γ, ((B.assn.star F).sat γ).Nonempty → Precise T.sem (B.at γ))
    (hH : ∀ γ, ((B.assn.star F).sat γ).Nonempty → ∀ w ∈ T.sem (B.at γ), NoHeld w)
    (hc : Updated Sg 𝓔 Ax true eqfx (.reg .tot (.arr .unit ((Ref.obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ)
      c ((child false B Q F).and Φ) εc))
    (hr : Updated Sg 𝓔 Ax true eqfx (.reg .tot L.wk p ((handle (.var .z) Q.wk).star F.wk) (𝓔.wk ε))) :
    Updated Sg 𝓔 Ax true eqfx (.reg .tot L (.fork B Q c p) (B.assn.star F) (𝓔.seq 𝓔.fork (𝓔.par εc ε))) :=
  .forkTotal hB hH (consequence hc (child_pure hp he)) hr

theorem cong_fork (hp : Φ.IsPure) (he : (B.assn.star F).Entails Φ)
    (hB : ∀ γ, ((B.assn.star F).sat γ).Nonempty → Precise T.sem (B.at γ))
    (hc : Updated Sg 𝓔 Ax true eqfx (.eqReg b (.arr .unit ((obsAny T (.unit :: Γ)).star Q.wk.assn) φ)
      c c' ((child false B Q F).and Φ)))
    (hr : Updated Sg 𝓔 Ax true eqfx (.eqReg b L.wk p p' ((handle (.var .z) Q.wk).star F.wk))) :
    Updated Sg 𝓔 Ax true eqfx (.eqReg b L (.fork B Q c p) (.fork B Q c' p') (B.assn.star F)) :=
  .congFork hB (inherit_step (.eqConseq hc (child_pure hp he)) rfl) hr

/-- A context with its hole in the child. The parent is unchanged. -/
theorem child_hole (hp : Φ.IsPure) (he : (B.assn.star F).Entails Φ)
    (hB : ∀ γ, ((B.assn.star F).sat γ).Nonempty → Precise T.sem (B.at γ))
    (hc : Updated Sg 𝓔 Ax true eqfx (.eqReg b (.arr .unit ((obsAny T (.unit :: Γ)).star Q.wk.assn) φ)
      c c' ((child false B Q F).and Φ)))
    (hr : Updated Sg 𝓔 Ax true eqfx (.reg .part L.wk p ((handle (.var .z) Q.wk).star F.wk) (𝓔.wk ε))) :
    Updated Sg 𝓔 Ax true eqfx (.eqReg b L (.fork B Q c p) (.fork B Q c' p) (B.assn.star F)) :=
  cong_fork hp he hB hc (inherit_step (.reflReg hr) rfl)

end SSA.RefinedConcurrent.Proofs
