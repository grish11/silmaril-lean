module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4Inv.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStage.Defs

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolStage
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem proof_infs_of_stage {J₀ : Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
    {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}
    (hS : StageInfOk M sem J₀ J' sd c c' τ)
    (H : UnifHypR M sem (Machine.namesPost J₀) J' sd c c' τ)
    (hJ₀ : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ a p, (a, p) ∈ J₀ → (π • a, π • p) ∈ J₀)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) →
      (a, p) ∈ Machine.namesPost J₀ D →
      LeRet M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} (hN : E.Named G)
    (hsdG : sd ⊆ G)
    (hT : ∀ (q : E.Q) (B N : Finset 𝔸) (l : MvLbl 𝔸 W Fml Y) (acc : Bool) (q' : E.Q),
      E.move q B N l acc q' → N = B)
    {s : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t : 𝔸} {a : A}
    {p : Part 𝔸 W Fml} {ot : Option Fml} {o : LibSt 𝔸 S W Fml Y E.Q}
    (hB : LBdry M sem E (fun _ => False) G (Machine.namesPost J₀) c' τ s D T t a p ot o)
    (hi : (sys M sem (Env.liberal M sem E fun _ => False)).Inf
      (D, Cfg.one T t (Tree.dagger c a) p ot, o)) :
    (sys M sem E).Inf s := by
  refine ⟨fun s => (sys M sem E).Inf s ∨
    ∃ (s₃ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q) (D₂ : Finset 𝔸) (T₂ : Tbl 𝔸 W Fml) (t₂ : 𝔸)
      (a₂ : A) (p₂ : Part 𝔸 W Fml) (ot₂ : Option Fml) (o₂ : LibSt 𝔸 S W Fml Y E.Q),
      (sys M sem E).Reach s s₃ ∧
        LBdry M sem E (fun _ => False) G (Machine.namesPost J₀) c' τ s₃ D₂ T₂ t₂ a₂ p₂ ot₂ o₂ ∧
        (sys M sem (Env.liberal M sem E fun _ => False)).Inf
          (D₂, Cfg.one T₂ t₂ (Tree.dagger c a₂) p₂ ot₂, o₂),
    Or.inr ⟨s, D, T, t, a, p, ot, o, Sys.Reach.refl _, hB, hi⟩, ?_⟩
  rintro s (hs | ⟨s₃, D₂, T₂, t₂, a₂, p₂, ot₂, o₂, hr, hB₂, hi₂⟩)
  · obtain ⟨s₁, s₂, h1, h2, h3⟩ := hs.unfold
    exact ⟨s₁, s₂, h1, h2, Or.inl h3⟩
  · rcases hS H hJ₀ hle E G hN hsdG hT s₃ D₂ T₂ t₂ a₂ p₂ ot₂ o₂ hB₂ hi₂ with
      hs | ⟨s₁, s₂, s₃', D₃, T₃, t₃, a₃, p₃, ot₃, o₃, h1, h2, h3, hB₃, hi₃⟩
    · obtain ⟨s₁, s₂, h1, h2, h3⟩ := hs.unfold
      exact ⟨s₁, s₂, hr.trans h1, h2, Or.inl h3⟩
    · exact ⟨s₁, s₂, hr.trans h1, h2, Or.inr ⟨s₃', _, _, _, _, _, _, _, h3, hB₃, hi₃⟩⟩

theorem proof_divF_of_stage {J₀ : Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
    {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}
    (hS : StageDivOk M sem J₀ J' sd c c' τ)
    (H : UnifHypR M sem (Machine.namesPost J₀) J' sd c c' τ)
    (hJ₀ : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ a p, (a, p) ∈ J₀ → (π • a, π • p) ∈ J₀)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) →
      (a, p) ∈ Machine.namesPost J₀ D →
      LeRet M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} {F : E.Q → Prop}
    (hN : E.Named G) (hsdG : sd ⊆ G)
    (hT : ∀ (q : E.Q) (B N : Finset 𝔸) (l : MvLbl 𝔸 W Fml Y) (acc : Bool) (q' : E.Q),
      E.move q B N l acc q' → N = B)
    (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q))
    (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    (hmk : ∀ q B N l q', ¬ E.move q B N l true q')
    {s : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t : 𝔸} {a : A}
    {p : Part 𝔸 W Fml} {ot : Option Fml} {o : LibSt 𝔸 S W Fml Y E.Q}
    (hB : LBdry M sem E F G (Machine.namesPost J₀) c' τ s D T t a p ot o)
    (hd : ∃ v, (sys M sem (Env.liberal M sem E F)).Reach
        (D, Cfg.one T t (Tree.dagger c a) p ot, o) v ∧ F v.2.2.env ∧ LibFut M sem E F v) :
    DivF M sem E F s := by

  have hagain : ∀ {s₃ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} {D₂ : Finset 𝔸} {T₂ : Tbl 𝔸 W Fml}
      {t₂ : 𝔸} {a₂ : A} {p₂ : Part 𝔸 W Fml} {ot₂ : Option Fml} {o₂ : LibSt 𝔸 S W Fml Y E.Q},
      F s₃.2.2 → LBdry M sem E F G (Machine.namesPost J₀) c' τ s₃ D₂ T₂ t₂ a₂ p₂ ot₂ o₂ →
      LibFut M sem E F (D₂, Cfg.one T₂ t₂ (Tree.dagger c a₂) p₂ ot₂, o₂) →
      ∃ v, (sys M sem (Env.liberal M sem E F)).Reach
        (D₂, Cfg.one T₂ t₂ (Tree.dagger c a₂) p₂ ot₂, o₂) v ∧ F v.2.2.env ∧ LibFut M sem E F v := by
    intro s₃ D₂ T₂ t₂ a₂ p₂ ot₂ o₂ hFs hB₂ hL
    refine ⟨_, Sys.Reach.refl _, ?_, hL⟩
    obtain ⟨π, m, hj⟩ := hB₂.link
    have he : s₃.2.2 = π • o₂.env := hj.base.base.env
    have h := hF π⁻¹ (fun a ha => FinPerm.inv_apply_of_fixes (hj.base.base.fixG a ha)) _
      (he ▸ hFs)
    rwa [inv_smul_smul] at h

  rcases hS H hJ₀ hle E G F hN hsdG hT hF hstuck hmk s D T t a p ot o hB hd with
    h | ⟨s₀, D₀, T₀, t₀, a₀, p₀, ot₀, o₀, hr₀, hFs₀, hB₀, hL₀, -⟩
  · exact h
  refine ⟨s₀, hr₀, hFs₀, ?_⟩
  have hstepF : ∀ {s s' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}, (sys M sem E).step s s' →
      F s.2.2 → F s'.2.2 := fun {s s'} hst hFs => by
    rw [sreach_env (Relation.ReflTransGen.single hst)]
    exact hFs

  refine ⟨fun s => F s.2.2 ∧ ((sys M sem E).Div s ∨
    ∃ (s₃ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q) (D₂ : Finset 𝔸) (T₂ : Tbl 𝔸 W Fml) (t₂ : 𝔸)
      (a₂ : A) (p₂ : Part 𝔸 W Fml) (ot₂ : Option Fml) (o₂ : LibSt 𝔸 S W Fml Y E.Q),
      (sys M sem E).SReach s s₃ ∧
        LBdry M sem E F G (Machine.namesPost J₀) c' τ s₃ D₂ T₂ t₂ a₂ p₂ ot₂ o₂ ∧
        LibFut M sem E F (D₂, Cfg.one T₂ t₂ (Tree.dagger c a₂) p₂ ot₂, o₂)),
    ⟨hFs₀, Or.inr ⟨s₀, _, _, _, _, _, _, _, Relation.ReflTransGen.refl, hB₀, hL₀⟩⟩, ?_⟩
  have hdiv : ∀ s : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q, F s.2.2 → (sys M sem E).Div s →
      (sys M sem E).bot s ∨ ∃ s', (sys M sem E).step s s' ∧ F s'.2.2 ∧
        ((sys M sem E).Div s' ∨
    ∃ (s₃ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q) (D₂ : Finset 𝔸) (T₂ : Tbl 𝔸 W Fml) (t₂ : 𝔸)
      (a₂ : A) (p₂ : Part 𝔸 W Fml) (ot₂ : Option Fml) (o₂ : LibSt 𝔸 S W Fml Y E.Q),
      (sys M sem E).SReach s' s₃ ∧
        LBdry M sem E F G (Machine.namesPost J₀) c' τ s₃ D₂ T₂ t₂ a₂ p₂ ot₂ o₂ ∧
        LibFut M sem E F (D₂, Cfg.one T₂ t₂ (Tree.dagger c a₂) p₂ ot₂, o₂)) :=
    fun s hFs hs => by
      rcases hs.unfold with hb | ⟨s', hst, hd'⟩
      · exact Or.inl hb
      · exact Or.inr ⟨s', hst, hstepF hst hFs, Or.inl hd'⟩
  rintro s ⟨hFs, hs | ⟨s₃, D₂, T₂, t₂, a₂, p₂, ot₂, o₂, hsr, hB₂, hL₂⟩⟩
  · exact hdiv s hFs hs
  · rcases Relation.ReflTransGen.cases_head hsr with rfl | ⟨s', hst, hsr'⟩
    ·
      rcases hS H hJ₀ hle E G F hN hsdG hT hF hstuck hmk s D₂ T₂ t₂ a₂ p₂ ot₂ o₂ hB₂
          (hagain hFs hB₂ hL₂) with
        hdv | ⟨s₃', D₃, T₃, t₃, a₃, p₃, ot₃, o₃, -, -, hB₃, hL₃, hprog⟩
      · exact hdiv s hFs (DivF.div (u := s) hstuck hdv hFs)
      · obtain ⟨v₁, v₂, h1, h2, h3⟩ := hprog hFs
        obtain ⟨hs1, hFv₁⟩ := sreach_of_stuck (u := s) hstuck h1 hFs
        have hFv₂ : F v₂.2.2 := hstepF h2 hFv₁
        obtain ⟨hs3, -⟩ := sreach_of_stuck hstuck h3 hFv₂
        rcases Relation.ReflTransGen.cases_head hs1 with rfl | ⟨s', hst, hrest⟩
        · exact Or.inr ⟨v₂, h2, hFv₂, Or.inr ⟨s₃', _, _, _, _, _, _, _, hs3, hB₃, hL₃⟩⟩
        · exact Or.inr ⟨s', hst, hstepF hst hFs,
            Or.inr ⟨s₃', _, _, _, _, _, _, _, (hrest.tail h2).trans hs3, hB₃, hL₃⟩⟩
    · exact Or.inr ⟨s', hst, hstepF hst hFs, Or.inr ⟨s₃, _, _, _, _, _, _, _, hsr', hB₂, hL₂⟩⟩

end

end SSA.V76b54c82.SC.Pool
