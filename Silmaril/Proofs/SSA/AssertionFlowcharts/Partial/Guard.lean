module

public import Silmaril.SSA.AssertionFlowcharts.Partial.Defs

public section

namespace Silmaril.SSA.AssertionFlowcharts.Partial.Proofs

open _root_.SSA Ref Nom AssertionCompleteness

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
    {S : Sig} {I : Model N S W} {Γ : Ctx S} {l k : S.LTy}

/-- Only silent runs, with the original state at a return. -/
@[expose] def Good (L : LTyR I Γ l) (γ : I.env Γ) (w : W) (c : I.T (I.lab l)) : Prop :=
  c = ⊥ ∨ ∃ y, c = Tree.ret y ∧ w ∈ L.at γ y

variable {L : LTyR I Γ l} {γ : I.env Γ} {w : W} {c : I.T (I.lab l)}

theorem Good.ret {y : I.lab l} (h : Good L γ w (Tree.ret y)) : w ∈ L.at γ y := by
  rcases h with h | ⟨x, e, hx⟩
  · exact (Tree.bot_ne_ret _ h.symm).elim
  · rwa [Tree.ret_inj e]

theorem Good.node {a κ} (h : Good L γ w (Tree.node a κ)) : False := by
  rcases h with h | ⟨_, h, _⟩
  · exact Tree.bot_ne_node _ _ h.symm
  · exact Tree.ret_ne_node _ _ _ h.symm

theorem Good.wk {A} (h : Good L γ w c) (x : I.ty A) : Good (L.wk (A := A)) (γ, x) w c := by
  rcases h with h | ⟨y, e, hw⟩
  · exact .inl h
  · exact .inr ⟨y, e, by rwa [LTyR.at_wk]⟩

theorem Good.bind {M : LTyR I Γ k} {t : I.T (I.lab k)} {f : I.lab k → I.T (I.lab l)}
    (h : Good L γ w (t.bind f)) (next : ∀ y, Good L γ w (f y) → w ∈ M.at γ y) :
    Good M γ w t := by
  rcases t.cases with rfl | ⟨y, rfl⟩ | ⟨a, κ, rfl⟩
  · exact .inl rfl
  · rw [Tree.ret_bind] at h
    exact .inr ⟨y, rfl, next y h⟩
  · rw [Tree.bind_node] at h
    exact h.node.elim

private theorem Good.smul (h : Good L γ w c) (π : FinPerm N) :
    Good L (π • γ) (π • w) (π • c) := by
  rcases h with rfl | ⟨y, rfl, hy⟩
  · exact .inl (Tree.smul_bot π)
  · exact .inr ⟨_, Tree.smul_ret π y, L.at_smul_mem π γ y w hy⟩

/-- Express the weakest silent precondition at every label of a record. -/
theorem guards (L : LTyR I Γ l) (t : RTm I Γ l (.lab k)) :
    ∃ M : LTyR I Γ k, ∀ γ x w, w ∈ M.at γ x ↔ Good L γ w (t.den γ x) := by
  induction k with
  | top => exact ⟨.top, fun _ x => x.elim⟩
  | arr A =>
    let P : Assn I (A :: Γ) :=
      ⟨fun δ => {w | Good L δ.1 w (t.den δ.1 δ.2)}, by
        rintro π ⟨γ, x⟩ w h
        have he := Good.smul h π
        rw [RTm.den_smul π t γ x] at he
        exact he⟩
    exact ⟨.arr A P .none, fun _ _ _ => Iff.rfl⟩
  | prod l k ih jh =>
    obtain ⟨M, h⟩ := ih (.fst t)
    obtain ⟨N, g⟩ := jh (.snd t)
    exact ⟨.prod M N, fun γ x => by cases x <;> [exact h γ _; exact g γ _]⟩

@[expose] def LabControl (sg : Specs I) (e : EffAlg I) (L : LTyR I Γ l)
    (t u : RTm I Γ l (.lab k)) (M : LTyR I Γ k) : Prop :=
  ∃ d : Der sg e (.eqLab L t u M), ControlEq d

private theorem narrow {M M' : LTyR I Γ k} (h : ∀ γ x, M'.at γ x ⊆ M.at γ x) :
    SubD M (M'.set .none) := by
  induction M with
  | top => cases M'; exact .top
  | arr =>
    cases M'
    exact .arr (fun δ => h δ.1 δ.2) (Fx.le_iff.mpr fun π q => (Fx.not_has_none π q).elim)
  | prod _ _ ih jh =>
    cases M'
    exact .prod (ih (fun γ x => h γ (.inl x))) (jh (fun γ x => h γ (.inr x)))

theorem LabControl.sub {sg : Specs I} {e : EffAlg I} {t u : RTm I Γ l (.lab k)} {M M' : LTyR I Γ k}
    (p : LabControl sg e L t u M) (h : ∀ γ x, M'.at γ x ⊆ M.at γ x) : LabControl sg e L t u M' := by
  obtain ⟨d, q⟩ := p
  exact ⟨_, (q.subEq (h2 := narrow h)).effEqLab (h2 := rfl) (h3 := LTyR.set_set ..)⟩

end Silmaril.SSA.AssertionFlowcharts.Partial.Proofs
