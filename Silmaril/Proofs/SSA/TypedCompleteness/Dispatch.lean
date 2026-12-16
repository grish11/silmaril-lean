module

public import Silmaril.SSA.TypedCompleteness.Defs
public import Silmaril.Proofs.SSA.TypedCompleteness.Syntax
public import Silmaril.SSA.BaseStructure.Thms

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.TypedCompleteness.Proofs

open Nom Ref SSA.Std HeapTypicality FootprintCompleteness
open Silmaril.SSA.AssertionCompleteness (realize fragment heapStraight)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
variable {Sg : Specs (model N)} {L : LTyR (model N) Γ l} {K : LTyR (model N) Γ k}
  {t : Lbl sig Γ l k} {m : Mode}

open BaseStructure (On NoReplace toDer)

theorem wk_set (K : LTyR (model N) Γ k) (φ : Fx) (A : sig.Ty) :
    (K.set φ).wk (A := A) = K.wk.set φ := by
  induction K with
  | arr | top => rfl
  | prod _ _ ih jh => exact congrArg₂ LTyR.prod ih jh

theorem wk_label (h : On Sg (effects N) NoReplace (.lab m L (realize (model N) t) K))
    (A : sig.Ty) :
    On Sg (effects N) NoReplace (.lab m (L.wk (A := A)) (realize (model N) t.wk) K.wk) := by
  rw [← realize_wk]
  exact BaseStructure.weaken (BaseStructure.heapSubst N) (by unfold NoReplace; decide)
    (fun _ => by unfold NoReplace; decide) (fun h => h rfl) h A

theorem typed_dispatch (v : Tm sig .pure Γ k.erase)
    (h : On Sg (effects N) NoReplace (.lab m L (realize (model N) t) (K.set .one))) :
    Der Sg (effects N) (.reg m L (realize (model N) (LTm.dispatch k v t))
      ((packed K).subst v) Fx.one) := by
  induction k generalizing Γ with
  | top => exact .abort v
  | arr A =>
    cases K with
    | arr _ U φ => exact .app (toDer h) v (Fx.one_le _)
  | prod a b ih jh =>
    cases K with
    | prod K₁ K₂ =>
      refine .subEffectReg (𝓔 := effects N) (ε := Fx.one.both Fx.one) ?_ (Fx.le_both (Fx.one_le _) (Fx.one_le _))
      refine .case (𝓔 := effects N) (ε := Fx.one) (ε' := Fx.one) ?_ ?_
      · have ht := wk_label h a.erase
        rw [wk_set] at ht
        refine .conseq (ih (K := K₁.wk) (.var .z) (.fst (by unfold NoReplace; decide) ht)) ?_
        rintro ⟨γ, x⟩ w ⟨hw, he⟩
        change w ∈ (LTyR.prod K₁ K₂).at γ ((model N).val v γ) at hw
        change (model N).val v γ = Sum.inl x at he
        rw [he] at hw
        change w ∈ K₁.wk.at (γ, x) ((model N).val (.var .z) (γ, x))
        simp only [Model.val, Model.var, LTyR.at_wk]
        exact hw
      · have ht := wk_label h b.erase
        rw [wk_set] at ht
        refine .conseq (jh (K := K₂.wk) (.var .z) (.snd (by unfold NoReplace; decide) ht)) ?_
        rintro ⟨γ, x⟩ w ⟨hw, he⟩
        change w ∈ (LTyR.prod K₁ K₂).at γ ((model N).val v γ) at hw
        change (model N).val v γ = Sum.inr x at he
        rw [he] at hw
        change w ∈ K₂.wk.at (γ, x) ((model N).val (.var .z) (γ, x))
        simp only [Model.val, Model.var, LTyR.at_wk]
        exact hw

theorem typed_dispatch_body
    (h : On Sg (effects N) NoReplace (.lab m L (realize (model N) t) (K.set .one))) :
    Der Sg (effects N) (.reg m L.wk (realize (model N) (LTm.dispatch k (.var .z) t.wk))
      (packed K) Fx.one) := by
  have ht := wk_label h k.erase
  rw [wk_set] at ht
  refine .conseq (typed_dispatch (.var .z) ht) ?_
  rintro ⟨γ, a⟩ w hw
  change w ∈ K.wk.at (γ, a) ((model N).val (.var .z) (γ, a))
  simp only [Model.val, Model.var, LTyR.at_wk]
  exact hw

theorem typed_pack (L : LTyR (model N) Γ l) :
    Der Sg (effects N) (.lab m (L.set .one) (realize (model N) (LTm.pack l .stoup)) (tagged L)) :=
  .lam (𝓔 := effects N) (ε := Fx.one) (typed_dispatch_body (t := .stoup) (K := L) (.stoup (by unfold NoReplace; decide)))

end SSA.TypedCompleteness.Proofs
