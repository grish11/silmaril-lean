module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageDiv.Defs
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageFwd.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolStageDiv
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal)
open _root_.SSA.Ve4af7af9.SC.Pool (libJoinF_atBot)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem proof_stageDivOk_of {J₀ : Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
    {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}
    (hL : ∀ a, M.LocalAct a) (hTok : TokNamed sem)
    (hLeft : StageLeftOk M sem (Machine.namesPost J₀) J' sd c c' τ)
    (hFw : StageFwdOk M sem J₀ J' sd c c' τ) (hBk : StageBackDivOk M sem J₀ J' sd c c' τ) :
    StageDivOk M sem J₀ J' sd c c' τ := by
  intro H hJ₀ hle E _ G F hN hsdG hT hFeq hstuck hmk s D T t a p ot o hB hd
  have hF := hB.first
  have hsd : sd ⊆ D := hsdG.trans hF.gD
  obtain ⟨π, m, hj⟩ := hB.link
  have hfut := libDiv_fut hstuck hd
  rcases hLeft H hle D D a p hsd hB.sup hB.mem (Env.liberal M sem E F) T t ot o subset_rfl hF.start
      (fits_one_iff.1 hF.fit) (fun x => F x.env) (fun x => x.pool.AtBot) hfut with h | h
  · exact Or.inl (libJoinF_fut H.hW H.hE H.hI H.hM hL H.hsem hTok hN hFeq hstuck hmk hj h)
  · obtain ⟨n₀, hn⟩ := hFw H hJ₀ hle E G F hN hsdG hT hFeq hstuck D T t a p ot o hF hB.mem hB.sup
      hB.conf h
    by_cases hFs : F s.2.2
    · by_cases hbot : Tree.dagger c' (τ a) = ⊥
      · refine Or.inl ⟨s, Sys.Reach.refl _, hFs, Sys.Div.of_bot ?_⟩
        refine libJoinF_atBot hj (Or.inl ⟨t, p, ?_⟩)
        rw [hbot]
        exact FMap.val_single_self _ _
      · obtain ⟨ℓ, hℓ⟩ := Tree.rounds_ne_ret_inr hbot
        rcases hBk H hJ₀ hle E G F hN hsdG hT hFeq hstuck hmk s D T t a p ot o (max n₀ ℓ) hB
            (hn _ (le_max_left _ _)) with
          h' | ⟨s₃, D₂, T₂, t₂, a₂, p₂, ot₂, o₂, hr, hFs₃, hB₃, hL₃, hprog⟩
        · exact Or.inl h'
        · exact Or.inr ⟨s₃, D₂, T₂, t₂, a₂, p₂, ot₂, o₂, hr, hFs₃, hB₃, hL₃,
            fun _ => hprog (hℓ _ (le_max_right _ _))⟩
    · rcases hBk H hJ₀ hle E G F hN hsdG hT hFeq hstuck hmk s D T t a p ot o n₀ hB
          (hn n₀ le_rfl) with
        h' | ⟨s₃, D₂, T₂, t₂, a₂, p₂, ot₂, o₂, hr, hFs₃, hB₃, hL₃, -⟩
      · exact Or.inl h'
      · exact Or.inr ⟨s₃, D₂, T₂, t₂, a₂, p₂, ot₂, o₂, hr, hFs₃, hB₃, hL₃,
          fun h => absurd h hFs⟩

theorem proof_stageFwdInfOk_of_fwd {J₀ : Set (A × Part 𝔸 W Fml)}
    {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)} {sd : Finset 𝔸}
    {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')}
    {τ : A → A'} (hFw : StageFwdOk M sem J₀ J' sd c c' τ) :
    StageFwdInfOk M sem J₀ J' sd c c' τ := by
  intro H hJ₀ hle E _ G hN hsdG hT D T t a p ot o hF hm ha hconf hinf
  obtain ⟨n₀, hn⟩ := hFw H hJ₀ hle E G (fun _ => False) hN hsdG hT (fun _ _ _ h => h)
    (fun _ h => h.elim) D T t a p ot o hF hm ha hconf (Or.inr (Or.inl hinf))
  refine ⟨n₀, ?_⟩
  rcases hn n₀ le_rfl with ⟨w, -, h, -⟩ | h | ⟨w, -, h, -⟩
  · exact h.2.elim
  · exact h
  · exact h.2.elim

theorem proof_stageSplitOk_of_fut {J₀ : Set (A × Part 𝔸 W Fml)}
    {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)} {sd : Finset 𝔸}
    {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')}
    {τ : A → A'} (hSp : StageSplitFutOk M sem J₀ J' sd c c' τ) :
    StageSplitOk M sem J₀ J' sd c c' τ := by
  intro H E _ G hN hsdG hT D T t a p ot o hF hm ha hinf
  obtain ⟨n₀, hn⟩ := hSp H E G (fun _ => False) hN hsdG hT (fun _ _ _ h => h)
    (fun _ h => h.elim) D T t a p ot o hF hm ha (Or.inr (Or.inl hinf))
  refine ⟨n₀, ?_⟩
  rcases hn n₀ le_rfl with ⟨w, -, h, -⟩ | h | ⟨w, -, h, -⟩
  · exact h.elim
  · exact h
  · exact h.elim

end

end SSA.V76b54c82.SC.Pool
