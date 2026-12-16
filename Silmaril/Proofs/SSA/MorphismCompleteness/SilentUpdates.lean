module

public import Silmaril.SSA.MorphismCompleteness.Update
import Silmaril.SSA.Krishnaswami.Iter.SubstLemmas.Thms

/-!
# Silent iteration with arbitrary pure updates

New proofs for Neel Krishnaswami's C3. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace Silmaril.SSA.MorphismCompleteness.Grades.Proofs

open _root_.SSA Ref
open AssertionCompleteness (realize ControlEq)
open AssertionFlowcharts.PureLoop (Control)

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
    {S : Sig} {I : Model N S W} {Γ : Ctx S} {l : S.LTy} {A : S.Ty}
    (f : Tm S .pure (A :: Γ) A) (v : Tm S .pure Γ A)

/-- All rounds silently return to the recursive label. Least iteration
diverges even if the orbit has infinitely many distinct payloads. -/
theorem update_den (γ : I.env Γ) : (realize I (update (l := l) f v)).den γ = ⊥ := by
  let F : I.ty A → I.T (I.lab l ⊕ I.ty A) := fun a => Tree.ret (.inr (I.val f (γ, a)))
  have h : Tree.dagger F (I.val v γ) = ⊥ := by
    by_contra hn
    obtain ⟨a, _, bad, _⟩ := Tree.dagger_ne_bot hn
    exact bad _ rfl
  change (Tree.dagger F (I.val v γ)).bind _ = _
  rw [h, Tree.bot_bind]

/-- The exact universal premise of all-partial C3. -/
theorem update_valid (i : AssertionCompleteness.Interpretation S) :
    (AssertionFlowcharts.Partial.language S).Valid i () (update (l := l) f v) (loop .unit) () := by
  apply (AssertionFlowcharts.Partial.valid_iff (r := update (l := l) f v) (s := loop .unit)
    ⟨trivial, trivial, trivial⟩ ⟨trivial, trivial, trivial⟩).mpr _ i
  intro j γ
  rw [update_den]
  exact ⟨.inl rfl, (update_den (l := l) (.var .z) .unit γ).symm⟩

variable (sg : Specs I) (e : EffAlg I) (L : LTyR I Γ l) (P : Assn I Γ)

private abbrev body (I : Model N S W) (l : S.LTy) (f : Tm S .pure (A :: Γ) A) :
    RTm I Γ (.prod l (.arr A)) (.lab (.arr A)) := .lam (.app (.snd .stoup) f)

private abbrev run (I : Model N S W) (l : S.LTy) (f : Tm S .pure (A :: Γ) A) :
    RTm I Γ l (.lab (.arr A)) := .fix .stoup (body I l f)

private theorem run_grade (δ : e.E (A :: Γ)) :
    Der sg e (.lab .part L (run I l f) (.arr A .top (e.fx δ))) :=
  .fix .stoup (.lam ((Der.snd .stoup).app f (Fx.le_refl _)))

private theorem weak (φ : Fx) : φ.le (e.fx (e.inhale (Γ := Γ))) :=
  ⟨fun p => (e.not_inhale _ p).elim, fun p => (e.not_inhale _ p).elim,
   fun p => (e.not_inhale _ p).elim⟩


/-- Independent typing with any grade. No action or ghost step is needed. -/
theorem update_typed (δ : e.E Γ) :
    Der sg e (.reg .part L (realize I (update f v)) P δ) := by
  exact ((run_grade f sg e L (e.wk δ)).app v (e.fx_wk δ)).conseq (fun _ _ _ => trivial)

/-- One deterministic grade at the loop argument context suffices.
No nonblocking or read-only region grades are needed. -/
theorem update_control {δ : e.E (A :: Γ)} (det : e.pred .det δ) :
    Control sg e L (realize I (update f v)) (realize I (loop .unit)) P := by
  let M : LTyR I Γ (.arr A) := .arr A .top (e.fx δ)
  let U : LTyR I Γ (.arr .unit) := .arr .unit .top .one
  let h : RTm I Γ (.arr .unit) (.lab (.arr A)) := .lam (.app .stoup .unit)
  let b : RTm I Γ (.prod l (.arr .unit)) (.lab (.arr .unit)) := .snd .stoup
  let t := body I l f
  let K := LTyR.prod L U
  have total : Der sg e (.lab .tot U h M) :=
    .lam (Der.stoup.app .unit (Fx.one_le _))
  have d : Der sg e (.lab .part K.wk (h.ssubst b).wk (M.wk (A := A))) :=
    (Der.lam (ε := e.wk δ) ((Der.snd .stoup).app .unit (Fx.one_le _))).subLab
      (.arr (fun _ _ h => h) (e.fx_wk δ))
  have proj := ControlEq.andBeta2 (d1 := .snd (.pair (.fst .stoup) d)) (d2 := d)
  have drop := proj.congApp (v := f) (v' := f) (h2 := fun _ => rfl)
  have cont : Der sg e (.reg .part (K.wk (A := A)) (.app (.snd .stoup) .unit) .top δ) :=
    (Der.snd .stoup).app .unit (Fx.one_le _)
  have beta : Control sg e K.wk (.app (h.ssubst b).wk f) (.app (.snd .stoup) .unit) .top :=
    ⟨_, ControlEq.arrBeta (v := f) (d1 := d.app f (Fx.le_refl _)) (d2 := cont)⟩
  have square := (drop.transReg beta.choose_spec).congLam (L := K) (φ := e.fx δ)
  have dh : Der sg e (.lab .part L (h.ssubst (.fix .stoup b)) M) :=
    .lam ((Der.fix (M := U.wk) .stoup (.snd .stoup)).app .unit (Fx.one_le _))
  have sim : ∃ d : Der sg e (.eqLab L (run I l f) (h.ssubst (.fix .stoup b)) M), ControlEq d :=
    ⟨_, square.fixSim (K := L) (M := M) (M' := U) (s := .stoup) (t := t) (t' := b) (h := h)
      (φ := e.fx δ) (φ' := .one) (φh := e.fx δ) (h1 := .inl det)
      (d2 := Der.lam (m := .part) ((Der.snd .stoup).app f (Fx.one_le _)))
      (d3 := Der.snd (m := .part) .stoup) (d4 := total) (d5 := run_grade f sg e L δ) (d6 := dh)⟩
  have eq := sim.choose_spec.congApp (v := v) (v' := v) (h2 := fun _ => rfl)
  have endpt : Der sg e (.reg .part L (realize I (loop .unit)) .top e.inhale) :=
    (Der.fix (M := U) .stoup (.snd .stoup)).app .unit (Fx.one_le _)
  have finish : Control sg e L (.app (h.ssubst (.fix .stoup b)) v) (realize I (loop .unit)) .top :=
    ⟨_, ControlEq.arrBeta (v := v) (d1 := dh.app v (weak e _)) (d2 := endpt)⟩
  exact ⟨_, (eq.transReg finish.choose_spec).conseqEq (h2 := fun _ _ _ => trivial)⟩

/-- The payload need only be fixed on the admitted inputs. No
predicate on any region grade is needed for this use of congruence. -/
theorem fixed_control (ok : P.Entails ((Assn.eq f (.var .z)).subst v)) :
    Control sg e L (realize I (update f v)) (realize I (loop .unit)) P := by
  let Q : Assn I (A :: Γ) := .eq f (.var .z)
  let φ := e.fx (e.inhale (Γ := A :: Γ))
  let M := LTyR.arr A Q φ
  let K := LTyR.prod L M
  let x : Tm S .pure (A :: Γ) A := .var .z
  have guard (z : Tm S .pure (A :: Γ) A) (hz : ∀ γ, (Q.sat γ).Nonempty → I.val z γ = γ.2) :
      Der sg e (.reg .part K.wk (.app (.snd .stoup) z) Q e.inhale) := by
    apply ((Der.snd (L := K.wk) .stoup).app z (Fx.le_refl φ)).conseq
    rintro ⟨γ, a⟩ w hw
    change w ∈ Q.sat (γ, I.val z (γ, a))
    rw [hz _ ⟨w, hw⟩]
    exact hw
  have hx : ∀ γ, (Q.sat γ).Nonempty → I.val f γ = I.val x γ := fun _ ⟨_, h⟩ => h
  have ident (γ : I.env (A :: Γ)) : I.val x γ = γ.2 := by simp only [x, Model.val, Model.var]
  have a := guard f (fun γ h => (hx γ h).trans (ident γ))
  have b := guard x (fun γ _ => ident γ)
  let z : RTm I (A :: A :: Γ) (.prod l (.arr A)) .reg := .app (.snd .stoup) (.var .z)
  have sub (u : Tm S .pure (A :: Γ) A) : z.subst₁ u = .app (.snd .stoup) u := by
    simp [z, RTm.subst₁, RTm.subst, Tm.subst, Subst.cons]
  have eq : Control sg e K.wk (.app (.snd .stoup) f) (.app (.snd .stoup) x) Q := by
    rw [← sub f, ← sub x]
    exact ⟨_, ControlEq.rewrite (r := z) (h1 := hx) (d2 := (sub f).symm ▸ a)
      (d3 := (sub x).symm ▸ b)⟩
  have eta : ∃ d : Der sg e (.eqLab K (body I l x) (.snd .stoup) M), ControlEq d :=
    ⟨_, ControlEq.arrEta (d1 := b.lam) (d2 := .snd .stoup)⟩
  have edge := (eq.choose_spec.congLam (L := K) (φ := φ)).transLab eta.choose_spec
  have st : Der sg e (.lab .part L .stoup L) := .stoup
  have unfold := (ControlEq.reflLab (d1 := st)).congFix edge
  have region := (unfold.congApp (v := v) (v' := v) (h2 := fun _ => rfl)).conseqEq (h2 := ok)
  exact ⟨_, region.transReg (loop_control sg e L v .unit P).choose_spec⟩

/-- One unfolding changes only the starting payload. -/
theorem update_step :
    Control sg e L (realize I (update f v)) (realize I (update f (f.subst₁ v))) P := by
  let φ := e.fx (e.inhale (Γ := A :: Γ))
  let M : LTyR I Γ (.arr A) := .arr A .top φ
  let t := run I l f
  let r : RTm I (A :: Γ) l .reg := .app (.snd (.pair .stoup t.wk)) f
  have d : Der sg e (.lab .part L t M) := run_grade f sg e L _
  have inner : Der sg e (.lab .part L.wk (t.wk (A := A)) (.arr A .top (e.fx e.inhale))) :=
    run_grade f.wk₁ sg e L.wk e.inhale
  have dt : Der sg e (.lab .part L (.lam r) M) :=
    .lam ((Der.snd (.pair .stoup inner)).app f (weak e _))
  have eq := ControlEq.fixBeta (s := .stoup) (t := body I l f) (d1 := d) (d2 := dt)
  have start := eq.congApp (v := v) (v' := v) (h2 := fun _ => rfl)
  have simpR : r.subst₁ v = .app (.snd (.pair .stoup t)) (f.subst₁ v) := by
    change RTm.app (.snd (.pair .stoup (run I l (f.wk₁.subst ((Subst.id Γ).cons v).lift))))
      (f.subst₁ v) = _
    rw [Tm.wk₁_subst_cons_lift, Subst.lift_id, Tm.subst_id]
  have dr : Der sg e (.reg .part L (r.subst₁ v) .top e.inhale) := by
    rw [simpR]
    exact (Der.snd (.pair .stoup d)).app _ (weak e _)
  have beta : Control sg e L (.app (.lam r) v) (r.subst₁ v) .top :=
    ⟨_, ControlEq.arrBeta (d1 := dt.app v (weak e _)) (d2 := dr)⟩
  rw [simpR] at beta
  have proj := ControlEq.andBeta2 (d1 := .snd (.pair .stoup d)) (d2 := d)
  have endpt := proj.congApp (v := f.subst₁ v) (v' := f.subst₁ v) (h2 := fun _ => rfl)
  exact ⟨_, ((start.transReg beta.choose_spec).transReg endpt).conseqEq (h2 := fun _ _ _ => trivial)⟩

/-- A finite bound on the time to reach a fixed point gives a proof
for every bare algebra, including `blind`. The program still diverges. -/
theorem stable_control (n : ℕ) (ok : P.Entails ((Assn.eq f (.var .z)).subst (after f v n))) :
    Control sg e L (realize I (update f v)) (realize I (loop .unit)) P := by
  have steps (k : ℕ) : Control sg e L (realize I (update f v)) (realize I (update f (after f v k))) P := by
    induction k with
    | zero => exact ⟨_, .reflReg (d1 := update_typed f v sg e L P e.one)⟩
    | succ k ih => exact ⟨_, ih.choose_spec.transReg (update_step f (after f v k) sg e L P).choose_spec⟩
  exact ⟨_, (steps n).choose_spec.transReg (fixed_control f (after f v n) sg e L P ok).choose_spec⟩

end Silmaril.SSA.MorphismCompleteness.Grades.Proofs
