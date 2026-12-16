module

public import Silmaril.Proofs.SSA.AssertionFlowcharts.Iteration

/-! The invariant for congruence, the guarded uniqueness rule and
simulation. In particular the simulation map need not be pure. -/

public section

namespace Silmaril.SSA.AssertionFlowcharts.Proofs

open _root_.SSA Ref SepAlg

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W] {S : Sig}
    {I : Model N S W} {Γ : Ctx S} {l k j j' : S.LTy}

/-- If the tree is a return, the owned state itself satisfies the post. -/
theorem ret_post {γ : I.env Γ} {L : LTyR I Γ l} {P : Set W} {w : W} {x : I.lab l}
    {c : I.T (I.lab l)} (hc : I.M.Triple c P (L.post γ)) (hw : w ∈ P)
    (hx : c = Tree.ret x) : w ∈ L.at γ x := by
  subst c
  obtain ⟨w', hj, hy⟩ := hc.exits (LTyR.supports_post _ γ) hw (join_emp w)
    (Machine.Exits.ret x w) (by simp)
  have : w' = w := join_cancel hj (join_emp w)
  subst w'
  exact hy

variable {K : LTyR I Γ k} {M : LTyR I Γ j}
    {s s' : RTm I Γ l (.lab k)} {t t' : RTm I Γ (.prod k j) (.lab j)}

theorem cong_fix (ht : TypLab (.prod K M) t M)
    (hs : LabelReturn s s' K) (h : LabelReturn t t' M) :
    LabelReturn (.fix s t) (.fix s' t') M := by
  intro γ x w hw
  let inv (a : I.lab j) := w ∈ M.at γ a
  have hi (a b) (ha : inv a) (hb : t.den γ a = Tree.ret (.inr b)) : inv b :=
    ret_post (L := .prod K M) (x := .inr b) (ht γ a) ha hb
  have ho (a b) (ha : inv a) (hb : t.den γ a = Tree.ret (.inl b)) : w ∈ K.at γ b :=
    ret_post (L := .prod K M) (x := .inl b) (ht γ a) ha hb
  exact same_bind (loop_congr hi (fun a => h γ a w) hw)
    (fun y hy => hs γ y w (loop_post hi ho hw hy))

theorem unique {O : S.Ty} {M : LTyR I (O :: Γ) j}
    {u : RTm I Γ l (.lab j)}
    (ρ : I.ty O → I.ty O → Prop)
    (hρ : ∀ (π : Nom.FinPerm N) m n, ρ m n → ρ (π • m) (π • n))
    (wf : WellFounded ρ) (ht : TypLab (.prod K.wk (M.lower ρ hρ)) t.wk M)
    (hu : LabelReturn u (t.ssubst (.pair s u)) M.ex) :
    LabelReturn u (.fix s t) M.ex := by
  intro γ x w hw
  rw [LTyR.at_ex] at hw
  obtain ⟨n, hn⟩ := hw
  induction n using wf.induction generalizing x with
  | h n ih =>
    have hm : w ∈ M.ex.at γ x := by rw [LTyR.at_ex]; exact ⟨n, hn⟩
    intro y
    refine (hu γ x w hm y).trans ?_
    rw [RTm.den_fix_beta, RTm.den_ssubst, RTm.den_ssubst]
    apply same_bind (fun _ => Iff.rfl)
    rintro (z | a) ha
    · exact fun _ => Iff.rfl
    · have he := ht (γ, n) x
      rw [RTm.den_wk] at he
      have hr : w ∈ (M.lower ρ hρ).at (γ, n) a :=
        ret_post (L := .prod K.wk (M.lower ρ hρ)) (x := .inr a) he hn ha
      rw [LTyR.at_lower] at hr
      obtain ⟨m, hmn, hma⟩ := hr
      exact ih m hmn a hma

private theorem hat_exit {X Y Z : Type} (m : X → I.T Z) (t : I.T (Y ⊕ X)) (y : Y) :
    t.bind (Machine.hat m) = Tree.ret (.inl y) ↔ t = Tree.ret (.inl y) := by
  rw [bind_returns]
  constructor
  · rintro ⟨a | x, ht, h⟩
    · have he : a = y := Sum.inl.inj (Tree.ret_inj h)
      exact he ▸ ht
    · obtain ⟨_, _, he⟩ := (bind_returns ..).mp h
      exact (Sum.inr_ne_inl (Tree.ret_inj he)).elim
  · exact fun h => ⟨.inl y, h, rfl⟩

private theorem hat_step {X Y Z : Type} (m : X → I.T Z) (t : I.T (Y ⊕ X)) (z : Z) :
    t.bind (Machine.hat m) = Tree.ret (.inr z) ↔
      ∃ x, t = Tree.ret (.inr x) ∧ m x = Tree.ret z := by
  rw [bind_returns]
  constructor
  · rintro ⟨a | x, ht, h⟩
    · exact (Sum.inl_ne_inr (Tree.ret_inj h)).elim
    · obtain ⟨z', hm, he⟩ := (bind_returns ..).mp h
      have : z' = z := Sum.inr.inj (Tree.ret_inj he)
      exact ⟨x, ht, this ▸ hm⟩
  · rintro ⟨x, ht, hm⟩
    exact ⟨.inr x, ht, (bind_returns ..).mpr ⟨z, hm, rfl⟩⟩

theorem sim {t' : RTm I Γ (.prod k j') (.lab j')} {h : RTm I Γ j' (.lab j)}
    (ht : TypLab (.prod K M) t M)
    (eq : LabelReturn (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup))))
      (h.ssubst t') M) :
    LabelReturn (.fix s t) (h.ssubst (.fix s t')) M := by
  intro γ x w hw
  let inv (a : I.lab j) := w ∈ M.at γ a
  have hi (a b) (ha : inv a) (hb : t.den γ a = Tree.ret (.inr b)) : inv b :=
    ret_post (L := .prod K M) (x := .inr b) (ht γ a) ha hb
  have he (a) (ha : inv a) :
      SameReturn (Tree.bind (t.den γ a) (Machine.hat (h.den γ)))
        (Tree.bind (h.den γ a) (t'.den γ)) := by
    have ha' := eq γ a w ha
    rw [RTm.den_sim_left, RTm.den_ssubst] at ha'
    exact ha'
  have H : SameReturn (Tree.dagger (t.den γ) x)
      (Tree.bind (h.den γ x) (Tree.dagger (t'.den γ))) := by
    refine loop_sim hi ?_ ?_ hw
    · intro a y ha
      exact (hat_exit ..).symm.trans ((he a ha (.inl y)).trans (bind_returns ..))
    · intro a z ha
      exact (hat_step ..).symm.trans ((he a ha (.inr z)).trans (bind_returns ..))
  simp only [RTm.den_ssubst, RTm.den]
  rw [← Tree.bind_assoc]
  exact same_bind H (fun _ _ _ => Iff.rfl)

end Silmaril.SSA.AssertionFlowcharts.Proofs
