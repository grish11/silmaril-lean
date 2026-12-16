module

public import Silmaril.SSA.ExpressionReflection.Selection.Defs

public section

namespace SSA.ExpressionReflection.Proofs

open LexEquations Tm Observer

variable {S : Sig} {Γ Δ : Ctx S} {A B C : S.Ty} {F : Fragment}
  {O : Observer F Γ C} {a b : Tm S .imp Γ C}

theorem extends_id (O : Observer F Γ C) : O.Extends O (Ren.id Γ) := by
  refine ⟨fun _ _ _ h => h, fun _ _ _ h => ?_⟩
  simpa only [ren_id] using h

theorem agrees_trans {u v w : Tm S .pure Γ A} (h : O.Agrees u v) (g : O.Agrees v w) :
    O.Agrees u w :=
  fun k hk => (h k hk).trans (g k hk)

theorem agrees_pair {u v : Tm S .pure Γ A} {w z : Tm S .pure Γ B}
    (h : O.Agrees u v) (g : O.Agrees w z) : O.Agrees (.pair u w) (.pair v z) := by
  have l := agrees_map h (.pair (.var .z) w.wk)
  have r := agrees_map g (.pair v.wk (.var .z))
  simp only [subst₁, subst, Subst.cons, wk_subst_cons, subst_id, up_pure] at l r
  exact agrees_trans l r

private theorem agrees_inl {u v : Tm S .pure Γ A} (h : O.Agrees u v) :
    O.Agrees (.inl (B := B) u) (.inl v) := by
  simpa only [subst₁, subst, Subst.cons, up_pure] using agrees_map h (.inl (B := B) (.var .z))

private theorem agrees_inr {u v : Tm S .pure Γ B} (h : O.Agrees u v) :
    O.Agrees (.inr (A := A) u) (.inr v) := by
  simpa only [subst₁, subst, Subst.cons, up_pure] using agrees_map h (.inr (A := A) (.var .z))

theorem distinct_possible (h : O.Distinct a b) : Possible Γ :=
  fun ⟨v⟩ => h.ne (O.respects (ExprEq.initial_of_pure v h.fst h.snd))

private theorem pair_eq (v : Tm S .pure Γ (.prod A B)) :
    ExprEq F v.up (.pair (.letpair v.up (.var (.s .z))) (.letpair v.up (.var .z))) := by
  let x : Tm S .imp (.prod A B :: Γ) (.prod A B) := .var .z
  let y := Tm.pair (.letpair x (.var (.s .z))) (.letpair x (.var .z))
  have hx : F.fits x := trivial
  have hy : F.fits y := ⟨⟨trivial, trivial⟩, trivial, trivial⟩
  let u : Tm S .pure (B :: A :: Γ) A := .var (.s .z)
  let w : Tm S .pure (B :: A :: Γ) B := .var .z
  have e : ExprEq F (y.subst Subst.pair) (x.subst Subst.pair) := by
    have q := ExprEq.pair_congr (beta_pair (F := F) u w (.var (.s .z)) trivial)
      (beta_pair (F := F) u w (.var .z) trivial)
    simpa only [x, y, u, w, subst, Subst.pair, subst₂, Subst.cons, Subst.lift, wk, ren, Ren.wk, up] using q
  have r := (ExprEq.expand_pair hx).trans
    ((ExprEq.letpair_congr (.refl x hx) (e.ren _).symm).trans (ExprEq.expand_pair hy).symm)
  simpa only [x, y, subst, Subst.cons, Subst.lift, wk, ren, Ren.wk, up] using r.subst ((Subst.id Γ).cons v)

private theorem distinct_after (h : O.Distinct a b) (v : Tm S .pure Γ A) :
    (O.after v.up (F.fits_up v)).Distinct a.wk b.wk := by
  have x := (F.fits_ren a (Ren.wk (A := A))).2 h.fst
  have y := (F.fits_ren b (Ren.wk (A := A))).2 h.snd
  refine ⟨x, y, ?_⟩
  change O.sees (.let_ v.up a.wk) ≠ O.sees (.let_ v.up b.wk)
  rw [O.respects (ExprEq.beta v (a := a.wk) x), O.respects (ExprEq.beta v (a := b.wk) y),
    subst₁_wk, subst₁_wk]
  exact h.ne

private theorem distinct_case (h : O.Distinct a b) (v : Tm S .pure Γ (.sum A B)) :
    (∃ P : Observer F (A :: Γ) C, P.Extends O Ren.wk ∧ P.Distinct a.wk b.wk ∧
      P.Agrees v.wk (.inl (.var .z))) ∨
    (∃ P : Observer F (B :: Γ) C, P.Extends O Ren.wk ∧ P.Distinct a.wk b.wk ∧
      P.Agrees v.wk (.inr (.var .z))) := by
  have l := expand_constant v a h.fst
  have r := expand_constant v b h.snd
  by_cases x : O.sees (.case v.up a.wk a.wk) = O.sees (.case v.up b.wk a.wk)
  · have d : O.sees (.case v.up b.wk a.wk) ≠ O.sees (.case v.up b.wk b.wk) :=
      fun y => h.ne ((O.respects l).trans (x.trans (y.trans (O.respects r).symm)))
    exact .inr ⟨_, extends_right O v b.wk r.endpoints.2.2.1,
      ⟨l.endpoints.2.2.2, r.endpoints.2.2.2, d⟩, right_agrees O v _ _⟩
  · exact .inl ⟨_, extends_left O v a.wk l.endpoints.2.2.2,
      ⟨l.endpoints.2.2.1, r.endpoints.2.2.1, x⟩, left_agrees O v _ _⟩

/-- Choose constructor data for a value along a path that preserves the
distinction. Agreements made earlier in that path remain valid. -/
theorem select_data (h : O.Distinct a b) (v : Tm S .pure Γ A) :
    ∃ (Δ : Ctx S) (ρ : Ren Γ Δ) (P : Observer F Δ C) (d : Data Δ A),
      P.Extends O ρ ∧ P.Distinct (a.ren ρ) (b.ren ρ) ∧ P.Agrees (v.ren ρ) (reify A d) := by
  induction A generalizing Γ with
  | zero => exact (distinct_possible h ⟨v⟩).elim
  | unit =>
    refine ⟨_, Ren.id Γ, O, (), extends_id _, by simpa only [ren_id] using h, ?_⟩
    rw [ren_id]
    exact agrees_eq (.step (.terminal v _) (F.fits_up _) (F.fits_up _))
  | base x =>
    exact ⟨_, Ren.wk, _, .z, extends_after O v.up _, distinct_after h v, after_agrees O v⟩
  | prod A B il ir =>
    let u := v.letpair (.var (.s .z))
    let w := v.letpair (.var .z)
    have e : O.Agrees v (.pair u w) := by
      apply agrees_eq
      simpa only [u, w, up] using pair_eq (F := F) v
    obtain ⟨Δ, ρ, P, x, e₁, h₁, k₁⟩ := il h u
    obtain ⟨Θ, π, Q, y, e₂, h₂, k₂⟩ := ir h₁ (w.ren ρ)
    refine ⟨Θ, ρ.comp π, Q, (move π A x, y), extends_comp e₁ e₂, ?_, ?_⟩
    · simpa only [ren_ren] using h₂
    · have e' := e₂.2 (e₁.2 e)
      simp only [ren] at e'
      have k := agrees_trans e' (agrees_pair (e₂.2 k₁) k₂)
      simpa only [reify, reify_move, ren_ren] using k
  | sum A B il ir =>
    rcases distinct_case h v with ⟨P, e, d, f⟩ | ⟨P, e, d, f⟩
    · obtain ⟨Δ, ρ, Q, x, u, t, k⟩ := il d (.var .z)
      refine ⟨_, Ren.wk.comp ρ, Q, .inl x, extends_comp e u, ?_, ?_⟩
      · simpa only [wk, ren_ren] using t
      · have e' := u.2 f
        simp only [ren] at e' k
        simpa only [wk, ren_ren, reify, Sum.elim_inl] using agrees_trans e' (agrees_inl k)
    · obtain ⟨Δ, ρ, Q, x, u, t, k⟩ := ir d (.var .z)
      refine ⟨_, Ren.wk.comp ρ, Q, .inr x, extends_comp e u, ?_, ?_⟩
      · simpa only [wk, ren_ren] using t
      · have e' := u.2 f
        simp only [ren] at e' k
        simpa only [wk, ren_ren, reify, Sum.elim_inr] using agrees_trans e' (agrees_inr k)

end SSA.ExpressionReflection.Proofs
