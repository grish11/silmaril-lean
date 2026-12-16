module

public import Silmaril.SSA.ResourceLaws.Derivation.Thms
public import Silmaril.SSA.RuleCorrespondence.Control

/-!
# Equality up to a reset in the base proof system

New proofs for Neel Krishnaswami's *ssa-v2*, base §4.9 and theory §1.9.
See `NOTICES/KrishnaswamiSSA`. The label results complement the region
rule `Ref.RepresentationHavoc.useAfter` and the idempotence results in
`ResourceLaws`.
-/

public section

namespace SSA.RuleCorrespondence.Proofs

open Ref BaseStructure Nom Silmaril.SSA.FixIgnores

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Sg : Specs I} {E : EffAlg I} {Γ : Ctx S} {k l j : S.LTy}
  {K : LTyR I Γ k} {L : LTyR I Γ l} {M : LTyR I Γ j}

/-- Use a label equation modulo a reset that is absorbed by the actual
continuation. No typing of the fully inlined body is needed. -/
theorem derive_label_use {t u : RTm I Γ k (.lab j)} {z : RTm I Γ k (.lab k)} {c : RTm I Γ l (.lab k)}
    (hz : Der Sg E (.lab .part K z K)) (hc : Der Sg E (.lab .part L c K))
    (hzc : Der Sg E (.lab .part L (z.ssubst c) K)) (ignores : Der Sg E (.eqLab L c (z.ssubst c) K))
    (ht : Der Sg E (.lab .part K t M)) (hu : Der Sg E (.lab .part K u M))
    (ht' : Der Sg E (.lab .part K (t.ssubst z) M)) (hu' : Der Sg E (.lab .part K (u.ssubst z) M))
    (eq : Der Sg E (.eqLab K (t.ssubst z) (u.ssubst z) M)) :
    Der Sg E (.eqLab L (.slet c t) (.slet c u) M) := by
  have assoc : ∀ (v : RTm I Γ k (.lab j)), Der Sg E (.lab .part K v M) →
      Der Sg E (.lab .part K (v.ssubst z) M) → Der Sg E (.eqLab L (.slet c v) (.slet c (v.ssubst z)) M) := by
    intro v hv hv'
    have β := Der.stoupBetaLab (.sletLab hc (.sletLab hz hv)) (.sletLab hzc hv)
    exact (Der.congSletLab ignores (.reflLab hv)).transLab (β.symmLab.transLab
      (.congSletLab (.reflLab hc) (.stoupBetaLab (.sletLab hz hv) hv')))
  exact (assoc _ ht ht').transLab ((Der.congSletLab (.reflLab hc) eq).transLab (assoc _ hu hu').symmLab)

variable {A : S.Ty} {P Q Q' : Assn I (A :: Γ)} {t : RTm I Γ l (.lab (.arr A))}

private theorem argument_beta (r : RTm I (A :: Γ) l .reg) :
    (r.ren (Ren.wk (A := A)).lift).subst₁ (.var .z) = r := by
  rw [RTm.subst₁, ← subst_ofRen, subst_subst, ← Subst.lift_ofRen, Subst.lift_comp_cons, Subst.comp_id]
  have h : (Subst.ofRen (Ren.wk (Γ := Γ) (A := A))).cons (.var .z) = Subst.id (A :: Γ) := by
    funext B x
    cases x <;> rfl
  rw [h, subst_identity]

private theorem jump (d : Der Sg E (.lab .part (L.wk (A := A)) t.wk (inv P Q).wk)) :
    Der Sg E (.reg .part L.wk (.app t.wk (.var .z)) (P.star Q) E.inhale) := by
  refine .conseq (.app d (.var .z) ⟨E.not_inhale _, E.not_inhale _, E.not_inhale _⟩) ?_
  rintro ⟨γ, x⟩ w h
  simpa only [Assn.subst, Assn.map, Model.val, Model.var] using h

/-- Ignoring a precise part implies ignoring any stronger assertion
about that part. Only typings cross the argument binder. -/
theorem ignores_weaken (g : EffectSubst E) (hq : Silmaril.SSA.FixIgnores.Precise Q)
    (entail : Q'.Entails Q) (ht : Der Sg E (.lab .part L t (inv P Q)))
    (htA : Der Sg E (.lab .part (L.wk (A := A)) t.wk (inv P Q).wk))
    (hreset : Der Sg E (.lab .part (L.wk (A := A)) (hv Q t).wk (inv P Q).wk))
    (eq : Der Sg E (.eqLab L t (hv Q t) (inv P Q))) :
    Der Sg E (.eqLab L t (hv Q' t) (inv P Q')) := by
  have hq' : Silmaril.SSA.FixIgnores.Precise Q' := by
    intro γ w w₁ p₁ w₂ p₂ a b h₁ h₂ hx hy
    exact hq γ h₁ h₂ (entail γ hx) (entail γ hy)
  have stronger : (P.star Q').Entails (P.star Q) := by
    rintro γ _ ⟨a, b, ha, hb, hj⟩
    exact ⟨a, b, ha, entail γ hb, hj⟩
  have sub : SubD (inv P Q) (inv P Q') := .arr stronger (Fx.le_refl _)
  let r : RTm I (A :: Γ) l .reg := RTm.havoc Q (.app t.wk (.var .z))
  have d := ResourceLaws.havoc_typed g hq (jump htA)
  change Der Sg E (.reg .part _ r _ _) at d
  have β : Der Sg E (.eqReg L.wk (.app (hv Q t).wk (.var .z)) r (P.star Q)) := by
    rw [← argument_beta r] at d
    have b := Der.arrBeta (r := r.ren Ren.wk.lift) (jump hreset) d
    rw [argument_beta] at b
    exact b
  have small := d.conseq stronger
  have absorb := Der.havocAbsorb entail hq (ResourceLaws.havoc_typed g hq' small) small
  have cut : Der Sg E (.eqLab L (hv Q' (hv Q t)) (hv Q t) (inv P Q')) :=
    .congLam ((ResourceLaws.havoc_cong g hq' (β.conseqEq stronger)).transReg absorb)
  have e := eq.subEq sub
  have both := ResourceLaws.hv_cong g hq' (ht.subLab sub)
    ((ResourceLaws.hv_typed g hq htA).subLab sub)
    (ResourceLaws.hv_typed g hq' (htA.subLab sub.wk))
    (ResourceLaws.hv_typed g hq' (hreset.subLab sub.wk)) e
  exact e.transLab (both.transLab cut).symmLab

/-- Resetting at a jump absorbs a preceding havoc of the same part.
The entry may depend on the argument. The removed part is fixed before
the jump. The stoup itself needs no weakening lemma. -/
theorem jump_ignores {B : Assn I Γ} (g : EffectSubst E) (q : Silmaril.SSA.FixIgnores.Precise B)
    (v : Tm S .pure Γ A) :
    let r := RTm.app (entry B.wk) v
    Der Sg E (.eqReg (inv P B.wk) r (RTm.havoc B r) ((P.subst v).star B)) := by
  let U := inv P B.wk
  have d : Der Sg E (.lab .part U (entry B.wk) U) :=
    ResourceLaws.hv_typed g (fun γ => q γ.1) (.stoup (L := U.wk))
  have app : ∀ t, Der Sg E (.lab .part U t U) →
      Der Sg E (.reg .part U (.app t v) ((P.subst v).star B) E.inhale) := by
    intro t dt
    exact .app dt v ⟨E.not_inhale _, E.not_inhale _, E.not_inhale _⟩
  let r : RTm I (A :: Γ) (.arr A) .reg := RTm.havoc B.wk (.app .stoup (.var .z))
  have e : r.subst₁ v = RTm.havoc B (.app .stoup v) := by
    rw [RTm.subst₁, show r = RTm.havoc B.wk (.app .stoup (.var .z)) from rfl,
      subst_havoc, Assn.substS_wk_cons, Assn.substS_id]
    simp only [RTm.subst, Tm.subst, Subst.cons, Tm.up_pure]
  have h := app _ .stoup
  have b := ResourceLaws.havoc_typed g q h
  rw [← e] at b
  have β := Der.arrBeta (r := r) (app _ d) b
  rw [e] at β
  exact β.transReg ((ResourceLaws.havoc_cong g q β).transReg (ResourceLaws.havoc_idem g q h)).symmReg

end SSA.RuleCorrespondence.Proofs
