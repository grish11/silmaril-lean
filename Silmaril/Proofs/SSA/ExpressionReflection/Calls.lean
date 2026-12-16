module

public import Silmaril.SSA.ExpressionReflection.Calls.Defs

public section

namespace SSA.ExpressionReflection.Proofs

open LexEquations Tm Observer

variable {S : Sig} {Γ Δ : Ctx S} {A C : S.Ty} {F : Fragment} {M : Model S}
  {O : Observer F Γ C} {P : Observer F Δ C} {ρ : Ren Γ Δ} {t : Table Γ} {s : Table Δ}

theorem move_id (A : S.Ty) (x : Data Γ A) : move (Ren.id Γ) A x = x := by
  induction A with
  | base | unit => rfl
  | zero => nomatch x
  | prod A B l r => exact congrArg₂ Prod.mk (l _) (r _)
  | sum A B l r =>
    cases x with
    | inl x => exact congrArg Sum.inl (l x)
    | inr x => exact congrArg Sum.inr (r x)

theorem push_valid (h : t.Valid O) (e : P.Extends O ρ) : (t.push ρ).Valid P := by
  constructor
  · rintro p _ _ _ ⟨x,y,k,rfl,rfl⟩ ⟨u,v,l,j,rfl⟩
    cases map_inj _ e.1 _ j
    rw [h.1 _ _ _ _ k l]
  · rintro p _ _ ⟨x,y,k,rfl,rfl⟩
    simpa only [reify_move, ren] using e.2 (h.2 p x y k)

theorem push_includes (t : Table Γ) (ρ : Ren Γ Δ) : (t.push ρ).Includes t ρ :=
  fun _ x y h => ⟨x,y,h,rfl,rfl⟩

private theorem valid_add (h : t.Valid O) (p : S.POp) (x : Data Γ (S.psrc p))
    (y : Data Γ (S.ptrg p)) (n : ¬ ∃ z, t p x z)
    (e : O.Agrees (.pop p (reify _ x)) (reify _ y)) : (t.add p x y).Valid O := by
  constructor
  · rintro q a b c (k | ⟨rfl,rfl,rfl⟩) (l | ⟨j,g,u⟩)
    · exact h.1 _ _ _ _ k l
    · cases j
      subst a
      exact (n ⟨_,k⟩).elim
    · exact (n ⟨_,l⟩).elim
    · exact u
  · rintro q a b (k | ⟨rfl,rfl,rfl⟩)
    · exact h.2 _ _ _ k
    · exact e

/-- Every interpretation of the extended table restricts to an
interpretation of the earlier one with the same atom names. -/
theorem restrict_names (e : P.Extends O ρ) (u : s.Includes t ρ) (r : Realizes M s) :
    ∃ n : Realizes M t, n.name = Naming.pre r.name ρ := by
  refine ⟨⟨Naming.pre r.name ρ, fun b => (r.inj b).comp (e.1 b), ?_⟩, rfl⟩
  intro p x y h
  have k := r.calls _ _ _ (u p x y h)
  simp only [move, map_comp] at k
  exact k

/-- Reuse a previous answer, or select a new one in an extended
context. Both the observation and the partial interpretation survive. -/
theorem answer {a b : Tm S .imp Γ C} (h : O.Distinct a b) (k : t.Valid O)
    (p : S.POp) (x : Data Γ (S.psrc p)) :
    ∃ (Δ : Ctx S) (ρ : Ren Γ Δ) (P : Observer F Δ C) (s : Table Δ) (y : Data Δ (S.ptrg p)),
      P.Extends O ρ ∧ P.Distinct (a.ren ρ) (b.ren ρ) ∧ s.Includes t ρ ∧ s.Valid P ∧
        s p (move ρ _ x) y := by
  by_cases n : ∃ y, t p x y
  · obtain ⟨y, hy⟩ := n
    refine ⟨_, Ren.id Γ, O, t, y, extends_id _, by simpa only [ren_id] using h, ?_, k, ?_⟩
    · intro q u v f
      simpa only [move_id] using f
    · simpa only [move_id] using hy
  obtain ⟨Δ, ρ, P, y, e, f, g⟩ := select_data h (.pop p (reify _ x))
  have fresh : ¬ ∃ z, t.push ρ p (move ρ _ x) z := by
    rintro ⟨_,u,v,w,i,_⟩
    cases map_inj _ e.1 _ i
    exact n ⟨_,w⟩
  refine ⟨Δ, ρ, P, (t.push ρ).add p (move ρ _ x) y, y, e, f,
    fun q u v w => .inl (push_includes t ρ q u v w), ?_, .inr ⟨rfl, rfl, rfl⟩⟩
  apply valid_add (push_valid k e) _ _ _ fresh
  simpa only [reify_move, ren] using g

/-- If two continuations of the same computation are distinguished,
some constructor reply preserves the distinction. -/
theorem reply (v : Tm S .imp Γ A) (a b : Tm S .imp (A :: Γ) C)
    (h : O.Distinct (.let_ v a) (.let_ v b)) :
    ∃ (Δ : Ctx S) (ρ : Ren Γ Δ) (P : Observer F Δ C) (y : Data Δ A),
      P.Extends O ρ ∧ P.Distinct (a.subst ((Subst.ofRen ρ).cons (reify A y)))
        (b.subst ((Subst.ofRen ρ).cons (reify A y))) := by
  have k : (O.after v h.fst.1).Distinct a b := ⟨h.fst.2, h.snd.2, h.ne⟩
  obtain ⟨Δ, π, P, y, e, u, g⟩ := select_data k (.var .z)
  let ρ := Ren.wk.comp π
  let σ := (Subst.ofRen ρ).cons (reify A y)
  have f : ∀ ⦃B : S.Ty⦄ (x : Var (A :: Γ) B), P.Agrees (Subst.ofRen π x) (σ x) := by
    intro B x
    cases x with
    | z => simpa only [Subst.ofRen, σ, Subst.cons, ren] using g
    | s _ => exact fun _ _ => rfl
  refine ⟨Δ, ρ, P, y, extends_comp (extends_after O v _) e, (F.fits_subst _ _).2 k.fst,
    (F.fits_subst _ _).2 k.snd, ?_⟩
  change P.sees (a.subst σ) ≠ P.sees (b.subst σ)
  rw [← agrees_subst _ _ f a k.fst, ← agrees_subst _ _ f b k.snd, subst_ofRen, subst_ofRen]
  exact u.ne

end SSA.ExpressionReflection.Proofs
