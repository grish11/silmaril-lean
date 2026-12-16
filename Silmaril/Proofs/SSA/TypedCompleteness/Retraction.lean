module

public import Silmaril.SSA.TypedCompleteness.Defs
public import Silmaril.Proofs.SSA.TypedCompleteness.Tabulation
public import Silmaril.Proofs.SSA.TypedCompleteness.Dispatch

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

private theorem variable_call {A : sig.Ty} {U : Assn (model N) (A :: Γ)}
    {u : Lbl sig Γ l (.arr A)}
    (h : Der Sg (effects N) (.lab m (L.wk (A := A)) (realize (model N) u.wk)
      (LTyR.arr A U .one).wk)) :
    Der Sg (effects N) (.reg m L.wk (realize (model N) (.app u.wk (.var .z))) U Fx.one) := by
  refine .conseq (.app h (.var .z) (Fx.one_le _)) ?_
  rintro ⟨γ, x⟩ w hw
  change w ∈ U.sat (γ, (model N).val (Γ := A :: Γ) (.var .z) (γ, x))
  simpa only [Model.val, Model.var] using hw

theorem typed_unpack (L : LTyR (model N) Γ l) :
    Der Sg (effects N) (.lab m (tagged L) (realize (model N) (LTm.unpack l .stoup)) (L.set .one)) :=
  typed_tab (variable_call (u := .stoup) .stoup)

private theorem dispatch_substTop {A : sig.Ty} (v : Tm sig .pure (A :: Γ) k.erase) :
    (LTm.dispatch k (.var .z) t.wk).substTop v = LTm.dispatch k v t.wk := by
  rw [LTm.substTop, LTm.dispatch_subst, ← LTm.substTop, LTm.substTop_wk]
  simp only [Tm.subst, Subst.cons, Tm.up_pure]

private theorem dispatch_single (v : Tm sig .pure Γ k.erase) :
    (realize (model N) (LTm.dispatch k (.var .z) t.wk)).subst₁ v =
      realize (model N) (LTm.dispatch k v t) := by
  rw [realize_single, LTm.dispatch_var_subst₁]

theorem tab_dispatch
    (h : On Sg (effects N) NoReplace (.lab .part L (realize (model N) t) (K.set .one))) :
    Der Sg (effects N)
      (.eqLab L (realize (model N) (LTm.tab k (LTm.dispatch k (.var .z) t.wk)))
        (realize (model N) t) (K.set .one)) := by
  induction K with
  | top => exact .symmLab (.topEta (toDer h) .top)
  | arr A U φ =>
    have hr := typed_tab (typed_dispatch_body h)
    rw [LTm.tab, LTm.dispatch, realize, realize, ← realize_wk] at hr ⊢
    exact .arrEta hr (toDer h)
  | @prod a b K₁ K₂ ih jh =>
    have h₁ : On Sg (effects N) NoReplace (.lab .part L (realize (model N) (.fst t)) (K₁.set .one)) :=
      .fst (by unfold NoReplace; decide) h
    have h₂ : On Sg (effects N) NoReplace (.lab .part L (realize (model N) (.snd t)) (K₂.set .one)) :=
      .snd (by unfold NoReplace; decide) h
    refine .transLab ?_ (.andEta (.pair (toDer h₁) (toDer h₂)) (toDer h))
    rw [LTm.tab, dispatch_substTop, dispatch_substTop]
    refine .congPair (.transLab ?_ (ih h₁)) (.transLab ?_ (jh h₂))
    · refine .effEqLab (tab_cong (K := K₁) ?_) rfl (LTyR.set_set _ _ _).symm
      have ht := wk_label h a.erase
      rw [wk_set] at ht
      have hl := typed_dispatch (.inl (.var .z)) ht
      have hp : (packed K₁).Entails ((packed (LTyR.prod K₁ K₂).wk).subst (.inl (.var .z))) := by
        rintro ⟨γ, x⟩ w hw
        change w ∈ (LTyR.prod K₁ K₂).wk.at (γ, x) ((model N).val (.inl (.var .z)) (γ, x))
        simp only [Model.val, Model.var, LTyR.at_wk]
        exact hw
      have e := dispatch_single (N := N) (t := (LTm.fst t).wk) (.var .z)
      exact e ▸ Der.sumBetaL (hl.conseq hp) (e.symm ▸ typed_dispatch_body h₁)
    · refine .effEqLab (tab_cong (K := K₂) ?_) rfl (LTyR.set_set _ _ _).symm
      have ht := wk_label h b.erase
      rw [wk_set] at ht
      have hr := typed_dispatch (.inr (.var .z)) ht
      have hp : (packed K₂).Entails ((packed (LTyR.prod K₁ K₂).wk).subst (.inr (.var .z))) := by
        rintro ⟨γ, x⟩ w hw
        change w ∈ (LTyR.prod K₁ K₂).wk.at (γ, x) ((model N).val (.inr (.var .z)) (γ, x))
        simp only [Model.val, Model.var, LTyR.at_wk]
        exact hw
      have e := dispatch_single (N := N) (t := (LTm.snd t).wk) (.var .z)
      exact e ▸ Der.sumBetaR (hr.conseq hp) (e.symm ▸ typed_dispatch_body h₂)

private theorem tagged_wk (L : LTyR (model N) Γ l) (A : sig.Ty) :
    (tagged L).wk (A := A) = tagged L.wk := by
  apply congrArg (fun P => LTyR.arr l.erase P Fx.one)
  apply Assn.ext
  rintro ⟨δ, a⟩
  exact (LTyR.at_wk L δ a).symm

theorem unpack_pack (L : LTyR (model N) Γ l) :
    let u := realize (model N) (LTm.unpack l (LTm.pack l .stoup))
    Der Sg (effects N) (.lab .part (L.set .one) u (L.set .one)) ∧
    Der Sg (effects N) (.eqLab (L.set .one) u .stoup (L.set .one)) := by
  have hd : Der Sg (effects N) (.lab .part ((L.set .one).wk (A := l.erase))
      (realize (model N) (LTm.pack l .stoup).wk) (tagged L).wk) := by
    rw [wk_set, tagged_wk, LTm.wk, LTm.pack_ren]
    exact typed_pack L.wk
  have hc := variable_call hd
  have hs : On Sg (effects N) NoReplace (.lab .part (L.set .one) (realize (model N) .stoup) (L.set .one)) :=
    .stoup (by unfold NoReplace; decide)
  refine ⟨typed_tab hc, .transLab ?_ (tab_dispatch (t := .stoup) (K := L) hs)⟩
  refine .effEqLab (tab_cong (K := L) ?_) rfl (LTyR.set_set _ _ _).symm
  rw [LTm.wk, LTm.pack_ren] at hc ⊢
  have he := dispatch_single (N := N) (Γ := l.erase :: Γ) (k := l) (t := .stoup) (.var .z)
  exact he ▸ Der.arrBeta hc (he.symm ▸ typed_dispatch_body (t := .stoup) (K := L) hs)

end SSA.TypedCompleteness.Proofs
