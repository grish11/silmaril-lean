module

public import Silmaril.SSA.BaseStructure.Thms

/-!
# Derived base control rules

New proofs for Neel Krishnaswami's *ssa-v2*, theory §§0.3, 1.9.
See `NOTICES/KrishnaswamiSSA`. The equations are in the pinned
inductive system, with the endpoint typings required there.
-/

public section

namespace SSA.RuleCorrespondence.Proofs

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Sg : Specs I} {E : EffAlg I} {Γ : Ctx S} {k : S.LTy}
  {L : LTyR I Γ k} {A B : S.Ty} {P : Assn I Γ} {Q : Assn I (A :: Γ)} {φ : Fx}
  {t u : RTm I Γ k (.lab (.arr A))}

/-- (E3) At any model (including the model of parts), existential
quantification of a typed variable is left adjoint to weakening. -/
theorem exists_adjunction : Q.ex.Entails P ↔ Q.Entails P.wk := by
  exact ⟨fun h ⟨γ, a⟩ _ hw => h γ ⟨a, hw⟩, fun h γ _ ⟨a, hw⟩ => h (γ, a) hw⟩

/-- The identity substitution also preserves assertions embedded in ghosts. -/
theorem subst_identity {K : S.CTy} (t : RTm I Γ k K) : t.subst (Subst.id Γ) = t := by
  induction t <;> simp only [RTm.subst, Tm.subst_id, Subst.lift_id, Assn.substS_id, *]

/-- Arrow extensionality at the input predicate. Make both expansion
typings explicit, as required by the unrestricted pinned η rule. -/
theorem arrow_ext (ht : Der Sg E (.lab .part L t (.arr A Q φ)))
    (hu : Der Sg E (.lab .part L u (.arr A Q φ)))
    (hat : Der Sg E (.lab .part L (.lam (.app t.wk (.var .z))) (.arr A Q φ)))
    (hau : Der Sg E (.lab .part L (.lam (.app u.wk (.var .z))) (.arr A Q φ)))
    (eq : Der Sg E (.eqReg L.wk (.app t.wk (.var .z)) (.app u.wk (.var .z)) Q)) :
    Der Sg E (.eqLab L t u (.arr A Q φ)) := by
  exact (Der.arrEta hat ht).symmLab.transLab ((Der.congLam eq).transLab (.arrEta hau hu))

/-- A block with an impossible entry can be replaced. Unlike the live
arrow case, its η expansion requires no weakening hypothesis. -/
theorem dead_block {r : RTm I Γ (.prod k (.arr A)) .reg} {ε : E.E Γ}
    (ht : Der Sg E (.lab .part L t (.arr A .bot φ)))
    (hu : Der Sg E (.lab .part L u (.arr A .bot φ)))
    (hr : Der Sg E (.reg .part (.prod L (.arr A .bot φ)) r P ε)) :
    Der Sg E (.eqReg L (.slet (.pair .stoup t) r) (.slet (.pair .stoup u) r) P) := by
  have expand : ∀ a : RTm I Γ k (.lab (.arr A)),
      Der Sg E (.lab .part L (.lam (.app a.wk (.var .z))) (.arr A .bot Fx.none)) :=
    fun _ => .subLab (.lam .bot) (.arr (fun _ _ h => h) (Fx.le_none _))
  have eq := arrow_ext (ht.subLab (.set_none _)) (hu.subLab (.set_none _))
    (expand t) (expand u) (.botEq _ _)
  have e : Der Sg E (.eqLab L t u (.arr A .bot φ)) := .effEqLab eq rfl rfl
  exact .congSletReg (.congPair (.reflLab .stoup) e) (.reflReg hr)

variable {v : Tm S .pure Γ (.sum A B)} {r : RTm I (A :: Γ) k .reg} {s : RTm I (B :: Γ) k .reg}
  {ε δ ξ : E.E Γ}

private theorem rewrite_case {w : Tm S .pure Γ (.sum A B)}
    (eq : ∀ γ, (P.sat γ).Nonempty → I.val v γ = I.val w γ)
    (ht : Der Sg E (.reg .part L (.case v r s) P ε))
    (hu : Der Sg E (.reg .part L (.case w r s) P δ)) :
    Der Sg E (.eqReg L (.case v r s) (.case w r s) P) := by
  let σ : Subst Γ (.sum A B :: Γ) := Subst.ofRen Ren.wk
  let body := RTm.case (.var .z) (r.subst σ.lift) (s.subst σ.lift)
  have evaluate : ∀ x : Tm S .pure Γ (.sum A B), body.subst₁ x = .case x r s := by
    intro x
    simp only [body, σ, RTm.subst₁, RTm.subst, Tm.subst, Tm.up_pure, Subst.cons,
      BaseStructure.subst_subst, ← Subst.lift_comp, Subst.wk_comp_cons, Subst.lift_id, subst_identity]
  have h := Der.rewrite (Sg := Sg) (𝓔 := E) (L := L) (ε := ε) (ε' := δ) body eq
  rw [evaluate, evaluate] at h
  exact h ht hu

/-- A known left injection under the precondition selects the left branch. -/
theorem branch_left {x : Tm S .pure Γ A}
    (eq : ∀ γ, (P.sat γ).Nonempty → I.val v γ = I.val (.inl x) γ)
    (ht : Der Sg E (.reg .part L (.case v r s) P ε))
    (hu : Der Sg E (.reg .part L (.case (.inl x) r s) P δ))
    (hr : Der Sg E (.reg .part L (r.subst₁ x) P ξ)) :
    Der Sg E (.eqReg L (.case v r s) (r.subst₁ x) P) := by
  exact (rewrite_case eq ht hu).transReg (.sumBetaL hu hr)

/-- Symmetric rule for the right injection. -/
theorem branch_right {x : Tm S .pure Γ B}
    (eq : ∀ γ, (P.sat γ).Nonempty → I.val v γ = I.val (.inr x) γ)
    (ht : Der Sg E (.reg .part L (.case v r s) P ε))
    (hu : Der Sg E (.reg .part L (.case (.inr x) r s) P δ))
    (hs : Der Sg E (.reg .part L (s.subst₁ x) P ξ)) :
    Der Sg E (.eqReg L (.case v r s) (s.subst₁ x) P) := by
  exact (rewrite_case eq ht hu).transReg (.sumBetaR hu hs)

end SSA.RuleCorrespondence.Proofs
