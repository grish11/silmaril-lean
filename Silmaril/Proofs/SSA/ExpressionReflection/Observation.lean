module

public import Silmaril.SSA.ExpressionReflection.Observation.Defs

public section

namespace SSA.ExpressionReflection.Proofs

open LexEquations Tm Observer

variable {S : Sig} {Γ Δ Θ : Ctx S} {A B C D : S.Ty} {F : Fragment}
  {O : Observer F Γ C} {P : Observer F Δ C} {Q : Observer F Θ C}
  {v w : Tm S .pure Γ A}

theorem agrees_eq (e : ExprEq F v.up w.up) : O.Agrees v w := by
  intro k hk
  exact O.respects ((ExprEq.beta v hk).symm.trans ((.let_congr e (.refl k hk) : ExprEq _ _ _).trans
    (ExprEq.beta w hk)))

theorem agrees_map (h : O.Agrees v w) (g : Tm S .pure (A :: Γ) B) :
    O.Agrees (g.subst₁ v) (g.subst₁ w) := by
  intro k hk
  simpa only [substTop_subst₁] using h (k.substTop g) ((F.fits_subst _ _).2 hk)

theorem extends_comp {ρ : Ren Γ Δ} {π : Ren Δ Θ} (h : P.Extends O ρ) (k : Q.Extends P π) :
    Q.Extends O (ρ.comp π) := by
  refine ⟨fun b => (k.1 b).comp (h.1 b), fun _ _ _ e => ?_⟩
  simpa only [ren_ren] using k.2 (h.2 e)

private def swap : Ren (A :: B :: Γ) (B :: A :: Γ)
  | _, .z => .s .z
  | _, .s .z => .z
  | _, .s (.s x) => .s (.s x)

private theorem subst_swap (k : Tm S .imp (A :: B :: Γ) C) (x : Tm S .pure Γ A) :
    (k.ren swap).subst ((Subst.id Γ).cons x).lift = k.subst₁ x.wk := by
  rw [subst_ren, subst₁]
  congr 1
  funext D y
  cases y with
  | z => rfl
  | s y => cases y <;> rfl

private theorem wk_inj (b : S.Base) :
    Function.Injective (fun x : Names Γ b => Ren.wk (A := A) x) :=
  fun _ _ h => Var.s.inj h

theorem extends_after (O : Observer F Γ C) (a : Tm S .imp Γ B) (ha : F.fits a) :
    (O.after a ha).Extends O Ren.wk := by
  refine ⟨wk_inj, ?_⟩
  intro A v w e k hk
  have h := e (.let_ a.wk (k.ren swap)) ⟨(F.fits_ren _ _).2 ha, (F.fits_ren _ _).2 hk⟩
  simpa only [after, subst₁, subst, wk_subst_cons, subst_id, subst_swap, wk] using h

theorem extends_left (O : Observer F Γ C) (a : Tm S .pure Γ (.sum A B))
    (l : Tm S .imp (B :: Γ) C) (hl : F.fits l) : (O.left a l hl).Extends O Ren.wk := by
  refine ⟨wk_inj, ?_⟩
  intro D v w e k hk
  have h := e (.case a.up.wk (k.ren swap) l.wk₁)
    ⟨(F.fits_ren _ _).2 (F.fits_up a), (F.fits_ren _ _).2 hk, (F.fits_ren _ _).2 hl⟩
  simpa only [left, subst₁, subst, wk_subst_cons, wk₁_subst_cons_lift, Subst.lift_id, subst_id,
    subst_swap, wk] using h

theorem extends_right (O : Observer F Γ C) (a : Tm S .pure Γ (.sum A B))
    (k : Tm S .imp (A :: Γ) C) (hk : F.fits k) : (O.right a k hk).Extends O Ren.wk := by
  refine ⟨wk_inj, ?_⟩
  intro D v w e l hl
  have h := e (.case a.up.wk k.wk₁ (l.ren swap))
    ⟨(F.fits_ren _ _).2 (F.fits_up a), (F.fits_ren _ _).2 hk, (F.fits_ren _ _).2 hl⟩
  simpa only [right, subst₁, subst, wk_subst_cons, wk₁_subst_cons_lift, Subst.lift_id, subst_id,
    subst_swap, wk] using h

theorem after_agrees (O : Observer F Γ C) (v : Tm S .pure Γ A) :
    (O.after v.up (F.fits_up v)).Agrees v.wk (.var .z) := by
  intro k hk
  simp only [after]
  rw [O.respects (ExprEq.beta v ((F.fits_subst k _).2 hk)),
      O.respects (ExprEq.beta v ((F.fits_subst k _).2 hk))]
  simp only [subst₁, subst_subst, Subst.cons_comp, wk_subst_cons, subst_id, subst, Subst.cons, up_pure]

theorem beta_left (v : Tm S .pure Γ A) (k : Tm S .imp (A :: Γ) C)
    (l : Tm S .imp (B :: Γ) C) (hk : F.fits k) (hl : F.fits l) :
    ExprEq F (.case (.inl v.up) k l) (k.subst₁ v) :=
  (ExprEq.step (.case_beta_l v.up k l) ⟨F.fits_up v, hk, hl⟩ ⟨F.fits_up v, hk⟩).trans (ExprEq.beta v hk)

theorem beta_right (v : Tm S .pure Γ B) (k : Tm S .imp (A :: Γ) C)
    (l : Tm S .imp (B :: Γ) C) (hk : F.fits k) (hl : F.fits l) :
    ExprEq F (.case (.inr v.up) k l) (l.subst₁ v) :=
  (ExprEq.step (.case_beta_r v.up k l) ⟨F.fits_up v, hk, hl⟩ ⟨F.fits_up v, hl⟩).trans (ExprEq.beta v hl)

theorem beta_pair (v : Tm S .pure Γ A) (w : Tm S .pure Γ B)
    (k : Tm S .imp (B :: A :: Γ) C) (hk : F.fits k) :
    ExprEq F (.letpair (.pair v.up w.up) k) (k.subst₂ v w) := by
  have r := ExprEq.beta (w.wk (B := A)) hk
  rw [wk, up_ren] at r
  rw [subst₂_eq']
  exact (ExprEq.step (.pair_beta v.up w.up k) ⟨⟨F.fits_up v, F.fits_up w⟩, hk⟩
    ⟨F.fits_up v, r.endpoints.1⟩).trans
    ((ExprEq.let_congr (.refl _ (F.fits_up v)) r).trans (ExprEq.beta v r.endpoints.2))

private theorem expand_at (v : Tm S .pure Γ (.sum A B)) (k : Tm S .imp (.sum A B :: Γ) C)
    (hk : F.fits k) :
    ExprEq F (k.subst₁ v) (.case v.up (k.substTop (.inl (.var .z))) (k.substTop (.inr (.var .z)))) := by
  simpa only [subst₁, subst, Subst.cons, wk₁_subst_cons_lift, Subst.lift_id, subst_id]
    using (ExprEq.expand_sum hk).subst ((Subst.id Γ).cons v)

theorem expand_constant (v : Tm S .pure Γ (.sum A B)) (k : Tm S .imp Γ C) (hk : F.fits k) :
    ExprEq F k (.case v.up k.wk k.wk) := by
  have e := expand_at v k.wk ((F.fits_ren k _).2 hk)
  simpa only [subst₁_wk, substTop, wk_subst_cons, subst_id, Subst.wk_eq_ofRen, subst_ofRen] using e

private theorem subst_top_swap (k : Tm S .imp (D :: A :: Γ) C) (v : Tm S .pure (A :: Γ) D) :
    ((k.ren swap).subst (Subst.wk.cons v).lift).subst₁ (.var .z) = k.subst₁ v := by
  rw [subst_lift_subst₁, subst_ren, subst₁]
  congr 1
  funext B x
  cases x with
  | z => rfl
  | s x => cases x <;> rfl

private theorem expand_test (v : Tm S .pure Γ (.sum A B))
    (k : Tm S .imp (.sum A B :: A :: Γ) C) (l : Tm S .imp (.sum A B :: B :: Γ) C)
    (hk : F.fits k) (hl : F.fits l) :
    ExprEq F (.case v.up (k.subst₁ v.wk) (l.subst₁ v.wk))
      (.case v.up (k.subst₁ (.inl (.var .z))) (l.subst₁ (.inr (.var .z)))) := by
  let u := Tm.case (.var .z) (k.ren swap) (l.ren swap)
  have hu : F.fits u := ⟨trivial, (F.fits_ren _ _).2 hk, (F.fits_ren _ _).2 hl⟩
  have e := expand_at v u hu
  have eq : u.subst₁ v = .case v.up (k.subst₁ v.wk) (l.subst₁ v.wk) := by
    simp only [u, subst₁, subst, Subst.cons, subst_swap]
  rw [eq] at e
  refine e.trans (.case_congr (.refl _ (F.fits_up v)) ?_ ?_)
  · let σ := Subst.wk.cons (.inl (.var .z) : Tm S .pure (A :: Γ) (.sum A B))
    have p := beta_left (.var .z) ((k.ren swap).subst σ.lift) ((l.ren swap).subst σ.lift)
      ((F.fits_subst _ _).2 hu.2.1) ((F.fits_subst _ _).2 hu.2.2)
    simpa only [u, substTop, subst, Subst.cons, up, σ, subst_top_swap] using p
  · let σ := Subst.wk.cons (.inr (.var .z) : Tm S .pure (B :: Γ) (.sum A B))
    have p := beta_right (.var .z) ((k.ren swap).subst σ.lift) ((l.ren swap).subst σ.lift)
      ((F.fits_subst _ _).2 hu.2.1) ((F.fits_subst _ _).2 hu.2.2)
    simpa only [u, substTop, subst, Subst.cons, up, σ, subst_top_swap] using p

theorem left_agrees (O : Observer F Γ C) (v : Tm S .pure Γ (.sum A B))
    (l : Tm S .imp (B :: Γ) C) (hl : F.fits l) :
    (O.left v l hl).Agrees v.wk (.inl (.var .z)) := by
  intro k hk
  simpa only [left, subst₁_wk] using O.respects (expand_test v k l.wk hk ((F.fits_ren l _).2 hl))

theorem right_agrees (O : Observer F Γ C) (v : Tm S .pure Γ (.sum A B))
    (k : Tm S .imp (A :: Γ) C) (hk : F.fits k) :
    (O.right v k hk).Agrees v.wk (.inr (.var .z)) := by
  intro l hl
  simpa only [right, subst₁_wk] using O.respects (expand_test v k.wk l ((F.fits_ren k _).2 hk) hl)

end SSA.ExpressionReflection.Proofs
