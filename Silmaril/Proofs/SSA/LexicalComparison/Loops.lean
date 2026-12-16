module

public import Silmaril.SSA.LexicalComparison.Loops.Defs

public section

namespace SSA.LexicalComparison.Proofs

open LexEquations

variable {S : Sig} {Γ L : Ctx S} {M : S.LTy} {A : S.Ty}

theorem sharedCat_eqv (N : Ctx S) (f : Lbl S Γ (lty L) (lty N)) :
    LEqv (sharedCat N f) (LTm.cat N .stoup f) := by
  refine (LEqv.slet_beta _ _).trans ?_
  rw [LTm.cat_ssubst]
  exact LEqv.cat_congr N (.fst_pair _ _) (.snd_pair _ _)

private theorem D_rcd (N : Ctx S)
    (w : ∀ ⦃B : S.Ty⦄, Var N B → Lbl S Γ M (.arr B))
    (f : ∀ ⦃B : S.Ty⦄, Var N B → Tm S .imp (B :: Γ) M.erase)
    (h : ∀ ⦃B : S.Ty⦄ (x : Var N B), Eqv (w x).D (f x)) :
    Eqv (LTm.rcd N w).D (selectBlock N f) := by
  induction N with
  | nil => exact .refl _
  | cons _ _ ih =>
    exact .case_congr (.refl _) (ih _ _ fun _ x => h (.s x)).wk₁ (h .z).wk₁

private theorem D_group (N : Ctx S) (W : Blocks S Γ L N)
    (h : ∀ ⦃B : S.Ty⦄ (x : Var N B), Eqv (W x).tr.D (lower (W x))) :
    Eqv (LTm.cat N .stoup (LTm.whFix N fun _ x => (W x).tr)).D
      (runGroup N L fun _ x => lower (W x)) := by
  refine (Eqv.of_LEqv_lbl (sharedCat_eqv N _).symm).trans ?_
  have step : Eqv (LTm.whBody N fun _ x => (W x).tr).D
      (selectBlock N fun _ x => Tm.let_ (lower (W x)) (splitTag N L)) :=
    D_rcd N _ _ fun _ x => Eqv.let_congr (h x) (.refl _)
  refine Eqv.let_congr (.refl _) (Eqv.wk₁ (Eqv.case_congr (.refl _) (.refl _) (Eqv.wk₁ ?_)))
  exact (Eqv.let_eta _).trans (Eqv.iter_congr (.refl _) step.wk₁)

private theorem D_widen {ε : Eff} (a : Tm S ε Γ A) (r : Reg S (A :: Γ) M) :
    Eqv (a.C r).D (.let_ (widen a) r.D) := by
  cases ε with
  | pure => exact Eqv.D_C_pure a r
  | imp => exact Eqv.D_C a r

theorem lower_eqv (r : Rgn S Γ L) : Eqv r.tr.D (lower r) := by
  induction r with
  | br x a => rw [D_br]; exact .refl _
  | let_ a _ ih => exact (D_widen a _).trans (.let_congr (.refl _) ih)
  | letpair a r ih =>
    refine (D_widen a _).trans (?_ : Eqv _ (Tm.letpair (widen a) (lower r)))
    refine Eqv.trans ?_ (Eqv.letpair_bind _ _).symm
    simp only [LTm.D, Tm.up, LTm.D_ren_reg]
    exact .let_congr (.refl _) (.letpair_congr (.refl _) (ih.ren _))
  | case a r s ir is =>
    refine (D_widen a _).trans (?_ : Eqv _ (Tm.case (widen a) (lower r) (lower s)))
    refine Eqv.trans ?_ (Eqv.case_bind _ _ _).symm
    simp only [LTm.D, Tm.up, LTm.D_ren_reg]
    exact .let_congr (.refl _) (.case_congr (.refl _) ir.wk₁ is.wk₁)
  | wh N _ W ir iw => exact .let_congr ir (D_group N W iw)

private theorem depths_ren {ε : Eff} {Δ : Ctx S} (a : Tm S ε Γ A)
    (ρ : Ren Γ Δ) (d : Nat) : iterDepths (a.ren ρ) d = iterDepths a d := by
  induction a generalizing d Δ <;> simp only [Tm.ren, iterDepths, *]

private theorem depths_paper {ε : Eff} (a : Tm S ε Γ A) (h : Fragment.paper.fits a)
    (d : Nat) : iterDepths a d = [] := by
  induction a with
  | var _ | unit => rfl
  | pop _ _ ih | inl _ ih | inr _ ih | abort _ ih => exact ih h
  | eop _ _ ih => exact ih h.2
  | pair _ _ ia ib | let_ _ _ ia ib | letpair _ _ ia ib =>
    simp only [iterDepths, ia h.1, ib h.2, List.nil_append]
  | case _ _ _ ia ib ic =>
    simp only [iterDepths, ia h.1, ib h.2.1, ic h.2.2, List.nil_append]
  | iter _ _ _ _ => cases h

private theorem depths_split (N L : Ctx S) (d : Nat) :
    iterDepths (splitTag (Γ := Γ) N L) d = [] := by
  have h : (LTm.cat N (.fst .stoup) (.snd .stoup) :
      Lbl S Γ (.prod (lty L) (lty N)) (lty (N ++ L))).Pure :=
    LTm.Pure.cat N (.fst .stoup) (.snd .stoup)
  obtain ⟨v, e⟩ := h.D_lbl
  rw [splitTag, e]
  exact depths_paper _ (Fragment.fits_up _ v) d

private theorem depths_select (N : Ctx S)
    (f : ∀ ⦃B : S.Ty⦄, Var N B → Tm S .imp (B :: Γ) A) (d : Nat) :
    iterDepths (selectBlock N f) d = blockDepths N fun _ x => iterDepths (f x) d := by
  induction N with
  | nil => rfl
  | cons _ _ ih =>
    simp only [selectBlock, blockDepths, iterDepths, Tm.wk₁, depths_ren, ih, List.nil_append]

theorem depths_runGroup (N L : Ctx S)
    (w : ∀ ⦃B : S.Ty⦄, Var N B → Tm S .imp (B :: Γ) (lty (N ++ L)).erase) (d : Nat) :
    iterDepths (runGroup N L w) d = d :: blockDepths N (fun _ x => iterDepths (w x) (d + 1)) := by
  simp only [runGroup, iterDepths, Tm.wk₁, depths_ren, depths_split, depths_select,
    List.append_nil, List.nil_append]

theorem lower_depths (r : Rgn S Γ L) (h : IsPaper r) (d : Nat) :
    iterDepths (lower r) d = whereDepths r d := by
  induction r generalizing d with
  | br x a => exact depths_paper _ (Fragment.fits_up _ (exitTag x a)) d
  | let_ _ _ ih | letpair _ _ ih =>
    simp only [lower, iterDepths, whereDepths, depths_paper _ h.1, List.nil_append, ih h.2]
  | case _ _ _ il ir =>
    simp only [lower, iterDepths, whereDepths, depths_paper _ h.1, List.nil_append,
      il h.2.1, ir h.2.2]
  | wh N r W ir iw =>
    have e : ∀ ⦃B : S.Ty⦄ (x : Var N B),
        iterDepths (lower (W x)) (d + 1) = whereDepths (W x) (d + 1) :=
      fun _ x => iw x (h.2 x) (d + 1)
    simp only [lower, iterDepths, whereDepths, ir h.1, depths_runGroup, e]

end SSA.LexicalComparison.Proofs
