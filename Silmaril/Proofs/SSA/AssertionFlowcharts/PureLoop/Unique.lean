module

public import Silmaril.Proofs.SSA.AssertionFlowcharts.PureLoop.Equations
public import Silmaril.Proofs.SSA.AssertionFlowcharts.PureLoop.Variant
import Silmaril.SSA.AssertionFlowcharts.Thms

public section

namespace Silmaril.SSA.AssertionFlowcharts.PureLoop.Proofs

open _root_.SSA Ref Nom AssertionCompleteness

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W] {S : Sig}
    {I : Model N S W} {Γ : Ctx S} {A B : S.Ty}
    {sg : Specs I} {e : EffAlg I} {l : S.LTy}

/-- The putative solution exits with a value already present in the
environment. It will be bound by existential elimination. -/
abbrev result (I : Model N S W) (Γ : Ctx S) (A B : S.Ty) :
    RTm I (B :: Γ) (.arr B) (.lab (.arr A)) :=
  .lam (.app .stoup (.var (.s .z)))

variable (hj : PureJoin I e) (v : Transition (B :: Γ) A B)

include hj in
private theorem solution (P : Assn I (A :: B :: Γ))
    (hp : ∀ γ a w, w ∈ P.sat (γ, a) → Ends I v γ γ.2 a) :
    LabEq sg e (dest I (B :: Γ) B) (result I Γ A B)
      ((realize I (body v)).ssubst (.pair .stoup (result I Γ A B))) P := by
  let r : RTm I (A :: B :: Γ) (.arr B) .reg := .app .stoup (.var (.s .z))
  let t (C : S.Ty) : RTm I (C :: A :: B :: Γ) (.arr B) (.lab (.arr A)) :=
    .lam (.app .stoup (.var (.s (.s (.s .z)))))
  have ht (C) : Der sg e (.lab .part (dest I (C :: A :: B :: Γ) B) (t C)
      (dest I (C :: A :: B :: Γ) A)) := constant hj .stoup _ _
  have left : Control sg e (dest I _ B) (.app (.fst (.pair .stoup (t B))) (.var .z)) r.wk
      (P.wk.and (.inlTop v)) := by
    apply chain (fst_pair .stoup (ht B) (.var .z))
    apply jump_control
    rintro ⟨⟨γ, a⟩, y⟩ ⟨w, h, he⟩
    simpa only [Model.val, Model.var, Tm.ren, Ren.wk] using exit_value (hp γ a w h) he
  have right : Control sg e (dest I _ B) (.app (.snd (.pair .stoup (t A))) (.var .z)) r.wk
      (P.wk.and (.inrTop v)) := by
    apply chain (snd_pair .stoup (ht A) (.var .z))
    apply beta (app (ht A) _ (fun _ _ _ => trivial)) (app .stoup _ (fun _ _ _ => trivial))
    simp only [RTm.subst₁, RTm.subst, Tm.subst, Subst.cons, Tm.up_pure, Tm.ren, Ren.wk]; rfl
  have dc : Control sg e (dest I _ B)
      (.case v (.app (.fst (.pair .stoup (t B))) (.var .z))
        (.app (.snd (.pair .stoup (t A))) (.var .z))) r P := by
    refine branches r left right ?_ ?_ ?_ ?_ ?_
    · exact app .stoup _ (fun _ _ _ => trivial)
    · intro C Q; exact app .stoup _ (fun _ _ _ => trivial)
    all_goals simp only [r, RTm.wk, RTm.ren, RTm.substTop, RTm.subst₁, RTm.subst,
      Tm.ren, Ren.wk, Tm.subst, Subst.cons, Tm.up_pure]; rfl
  obtain ⟨_, h⟩ := dc
  exact ⟨_, h.symmReg.congLam (L := dest I (B :: Γ) B) (φ := .one)⟩

include hj in
theorem terminating (x : Tm S .pure (B :: Γ) A) (P : Assn I (B :: Γ))
    (hp : ∀ γ w, w ∈ P.sat γ → Ends I v γ γ.2 (I.val x γ)) :
    Control sg e (dest I (B :: Γ) B) (realize I (run v x)) (.app .stoup (.var .z)) P := by
  obtain ⟨O, f, ρ, sm, equi, wf, dec⟩ := variant I v
  let Q : Assn I (A :: O :: B :: Γ) := .pure
    (fun δ => δ.1.2 = f (δ.1.1, δ.2) ∧ Ends I v δ.1.1 δ.1.1.2 δ.2)
    (by
      rintro π ⟨⟨γ, n⟩, a⟩ ⟨he, path⟩
      exact ⟨(congrArg (π • ·) he).trans (sm π _).symm, smul_path π path⟩)
  let M := LTyR.arr A Q .one
  let L := dest I (B :: Γ) B
  let t := realize I (body v)
  let u := result I Γ A B
  have guarded : Der sg e (.lab .part (.prod L.wk (M.lower ρ equi)) t.wk M) := by
    apply body_typed hj (v.ren Ren.wk.lift)
    rintro ⟨γ, n⟩ a b w ⟨he, path⟩ hb
    rw [I.val_ren, I.renEnv_lift, I.renEnv_wk] at hb
    exact ⟨f (γ, b), he.symm ▸ dec _ _ _ _ path hb, rfl, next path hb⟩
  have typed : Der sg e (.lab .part L (.fix .stoup t) M.ex) := loop_typed hj v _
  have eq : ∃ d : Der sg e (.eqLab L u (t.ssubst (.pair .stoup u)) M.ex), ControlEq d := by
    apply solution hj v
    rintro γ a w ⟨n, _, h⟩
    exact h
  obtain ⟨_, he⟩ := eq
  have unique := he.fixUnique (ρ := ρ) (hρ := equi) (h1 := wf) (d2 := guarded) (d3 := typed)
  have h : Control sg e L (realize I (run v x)) (.app u x) P := by
    apply apply_eq ⟨_, unique.symmLab⟩ x
    exact fun γ w hw => ⟨f (γ, I.val x γ), rfl, hp γ w hw⟩
  apply chain h
  have ht : Der sg e (.lab .part L u (dest I _ A)) := constant hj .stoup _ _
  apply beta (app ht _ (fun _ _ _ => trivial)) (app .stoup _ (fun _ _ _ => trivial))
  simp only [RTm.subst₁, RTm.subst, Tm.subst, Subst.cons, Tm.up_pure]
  rfl

end Silmaril.SSA.AssertionFlowcharts.PureLoop.Proofs
