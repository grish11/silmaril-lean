module

public import Silmaril.Proofs.SSA.AssertionFlowcharts.Partial.Guard

public section

namespace Silmaril.SSA.AssertionFlowcharts.Partial.Proofs

open _root_.SSA Ref Nom AssertionCompleteness PureLoop

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
    {S : Sig} {I : Model N S W} {Γ : Ctx S} {l k j : S.LTy} {sg : Specs I} {e : EffAlg I}

private abbrev dead (I : Model N S W) (Γ : Ctx S) (l : S.LTy) := (Pointers.unrestricted I Γ l).and .bot

private theorem never {γ : I.env Γ} {x : I.lab l} {w : W} (hw : w ∈ (dead I Γ l).at γ x) : False := by
  rw [dead, LTyR.at_and] at hw
  exact hw.2

private def CutProof (sg : Specs I) (e : EffAlg I) : {a : S.CTy} → LTm S Γ l a → Prop
  | .reg, t => ∀ (L : LTyR I Γ l) (P : Assn I Γ),
      (∀ γ w, w ∈ P.sat γ → Good L γ w ((realize I t).den γ)) →
      Control sg e L (realize I t) (realize I (cut t)) P
  | .lab k, t => ∀ (L : LTyR I Γ l) (M : LTyR I Γ k),
      (∀ γ x w, w ∈ M.at γ x → Good L γ w ((realize I t).den γ x)) →
      LabControl sg e L (realize I t) (realize I (cut t)) M

/-- Use the weakest silent precondition of the whole fix as the
recursive contract. Unfolding once proves the invariant at each
back edge and the contract of the continuation at each forward edge. -/
private theorem cut_fix {s : LTm S Γ l (.lab k)} {t : LTm S Γ (.prod k j) (.lab j)}
    (hs : CutProof sg e s) (ht : CutProof sg e t) : CutProof sg e (.fix s t) := by
  intro L M h
  let u := realize I s
  let v := realize I t
  obtain ⟨K, hk⟩ := guards L u
  obtain ⟨J, hj⟩ := guards L (.fix u v)
  obtain ⟨_, a⟩ := hs L K (fun γ x w hw => (hk γ x w).mp hw)
  have inv γ x w (hw : w ∈ J.at γ x) : Good (.prod K J) γ w (v.den γ x) := by
    have hh := (hj γ x w).mp hw
    rw [RTm.den_fix_beta, RTm.den_ssubst] at hh
    apply Good.bind hh
    rintro (y | y) hy
    · exact (hk γ y w).mpr hy
    · exact (hj γ y w).mpr hy
  obtain ⟨_, b⟩ := ht (.prod K J) J inv
  have q : LabControl sg e L (realize I (.fix s t)) (realize I (cut (.fix s t))) J :=
    ⟨_, a.congFix b⟩
  exact q.sub (fun γ x w hw => (hj γ x w).mpr (h γ x w hw))

private theorem all_cut {a : S.CTy} (t : LTm S Γ l a) : CutProof sg e t := by
  induction t with
  | stoup =>
    intro L M h
    have q : LabControl sg e L .stoup .stoup L := ⟨_, .reflLab (d1 := .stoup)⟩
    exact q.sub (fun γ x w hw => Good.ret (h γ x w hw))
  | top =>
    intro L M _
    cases M
    exact ⟨_, .reflLab (d1 := .top)⟩
  | fst _ ih =>
    intro L M h
    obtain ⟨_, q⟩ := ih L (.prod M (dead I _ _)) (by
      rintro γ (x | y) w hw
      · exact h γ x w hw
      · exact (never hw).elim)
    exact ⟨_, q.congFst⟩
  | snd _ ih =>
    intro L M h
    obtain ⟨_, q⟩ := ih L (.prod (dead I _ _) M) (by
      rintro γ (x | y) w hw
      · exact (never hw).elim
      · exact h γ y w hw)
    exact ⟨_, q.congSnd⟩
  | pair _ _ ia ib =>
    intro L M h
    cases M with
    | prod A B =>
      obtain ⟨_, a⟩ := ia L A (fun γ x => h γ (.inl x))
      obtain ⟨_, b⟩ := ib L B (fun γ x => h γ (.inr x))
      exact ⟨_, a.congPair b⟩
  | lam _ ih =>
    intro L M h
    cases M with
    | arr A P φ =>
      obtain ⟨_, q⟩ := ih L.wk P (fun δ w hw => (h δ.1 δ.2 w hw).wk δ.2)
      exact ⟨_, q.congLam⟩
  | fix _ _ a b => exact cut_fix a b
  | app t v ih =>
    intro L P h
    obtain ⟨M, hm⟩ := guards L (realize I t)
    cases M with
    | arr A Q φ =>
      obtain ⟨_, q⟩ := ih L (.arr _ Q φ) (fun γ x w hw => (hm γ x w).mp hw)
      have hp : P.Entails (Q.subst v) := fun γ w hw => (hm γ (I.val v γ) w).mpr (h γ w hw)
      exact ⟨_, (q.congApp (v := v) (h2 := fun _ => rfl)).conseqEq (h2 := hp)⟩
  | let_ v _ ih =>
    intro L P h
    obtain ⟨_, q⟩ := ih L.wk (P.wk.and (.eqTop v)) (by
      rintro ⟨γ, x⟩ w ⟨hw, he⟩
      change x = I.val v γ at he
      subst x
      exact (h γ w hw).wk _)
    exact ⟨_, q.congLet (h1 := fun _ => rfl)⟩
  | op f v r _ =>
    intro L P h
    have hp : P.Entails .bot := by
      intro γ w hw
      have hv := h γ w hw
      simp only [realize, RTm.den, Model.act, actT, Tree.op] at hv
      erw [Tree.bind_node] at hv
      exact hv.node
    exact ⟨_, ControlEq.botEq.conseqEq (h2 := hp)⟩
  | letpair v _ ih =>
    intro L P h
    obtain ⟨_, q⟩ := ih L.wk.wk (P.wk.wk.and (.pairTop v)) (by
      rintro ⟨⟨γ, x⟩, y⟩ w ⟨hw, he⟩
      have hh := h γ w hw
      change I.val v γ = (x, y) at he
      simp only [realize, RTm.den, he] at hh
      exact (hh.wk x).wk y)
    exact ⟨_, q.congLetpair (h1 := fun _ => rfl)⟩
  | case v r s ir is' =>
    intro L P h
    obtain ⟨_, a⟩ := ir L.wk (P.wk.and (.inlTop v)) (by
      rintro ⟨γ, x⟩ w ⟨hw, he⟩
      have hh := h γ w hw
      change I.val v γ = Sum.inl x at he
      simp only [realize, RTm.den, he] at hh
      exact hh.wk x)
    obtain ⟨_, b⟩ := is' L.wk (P.wk.and (.inrTop v)) (by
      rintro ⟨γ, x⟩ w ⟨hw, he⟩
      have hh := h γ w hw
      change I.val v γ = Sum.inr x at he
      simp only [realize, RTm.den, he] at hh
      exact hh.wk x)
    exact ⟨_, a.congCase b (h1 := fun _ => rfl)⟩
  | abort v =>
    intro _ _ _
    exact ⟨_, ControlEq.botEq.conseqEq (h2 := fun γ => (I.val v γ).elim)⟩
  | @slet _ _ _ c t u it iu =>
    cases c with
    | lab _ =>
      intro L M h
      obtain ⟨K, hk⟩ := guards L (realize I t)
      obtain ⟨_, a⟩ := it L K (fun γ x w hw => (hk γ x w).mp hw)
      obtain ⟨_, b⟩ := iu K M (fun γ x w hw => (h γ x w hw).bind (fun y => (hk γ y w).mpr))
      exact ⟨_, a.congSletLab b⟩
    | reg =>
      intro L P h
      obtain ⟨K, hk⟩ := guards L (realize I t)
      obtain ⟨_, a⟩ := it L K (fun γ x w hw => (hk γ x w).mp hw)
      obtain ⟨_, b⟩ := iu K P (fun γ w hw => (h γ w hw).bind (fun y => (hk γ y w).mpr))
      exact ⟨_, a.congSletReg b⟩

theorem control_cut {L : LTyR I Γ l} {r : Reg S Γ l} {P : Assn I Γ}
    (h : ∀ γ w, w ∈ P.sat γ → Good L γ w ((realize I r).den γ)) :
    Control sg e L (realize I r) (realize I (cut r)) P :=
  all_cut r L P h

end Silmaril.SSA.AssertionFlowcharts.Partial.Proofs
