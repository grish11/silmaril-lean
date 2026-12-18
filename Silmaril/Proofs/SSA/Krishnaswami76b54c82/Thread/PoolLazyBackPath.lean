module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyBackOk.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyBackPath.Defs

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyBackPath
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzBd LzBd.one_not_seen LzPub LzSt SafeActs lzOf)
open _root_.SSA.V35c1ddb8.SC.Pool (PrAt)
open _root_.SSA.V4648594c.SC.Pool (BkGh BkStep bkSys)
open _root_.SSA.Ve2a996fe.SC.Pool (BackInv BackInvAt Env.lazyOf LzThr PrAt.of_move ShownAt
  backInv_of_seq bk_tr_cases)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

theorem proof_sys_step_env {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Z : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Z] {M : Machine 𝔸 S W}
    {L : SSA.Pool.Env 𝔸 W Fml Z} {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × L.Q}
    (h : (sys M sem L).step v v') : v'.2.2 = v.2.2 := by
  cases h
  rfl

theorem proof_sys_sreach_env {L : SSA.Pool.Env 𝔸 W Fml Z} {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × L.Q}
    (h : (sys M sem L).SReach v v') : v'.2.2 = v.2.2 := by
  induction h with
  | refl => rfl
  | tail _ hs ih => exact (proof_sys_step_env hs).trans ih

theorem proof_bkStep_of_step {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Z : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Z] {M : Machine 𝔸 S W}
    {L : SSA.Pool.Env 𝔸 W Fml Z} (v s' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × L.Q)
    (gh : BkGh 𝔸) (h : (sys M sem L).step v s') : ∃ gh', (bkSys M sem L).step (v, gh) (s', gh') := by
  obtain ⟨D, σ, q⟩ := v
  cases h with
  | mk hf hst hd => exact ⟨_, BkStep.mk (gh := gh) hf hst hd⟩

theorem proof_bk_tr_sys {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Z : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Z] {M : Machine 𝔸 S W}
    {L : SSA.Pool.Env 𝔸 W Fml Z} {v v' : (Finset 𝔸 × Cfg 𝔸 S W Fml Z × L.Q) × BkGh 𝔸}
    (h : (bkSys M sem L).tr v v') : (sys M sem L).tr v.1 v'.1 := by
  rcases h with hs | ⟨acc, hm, -⟩
  · cases hs with
    | mk hf hst hd => exact Or.inl (EStep.mk hf hst hd)
  · exact Or.inr ⟨acc, hm⟩

theorem proof_bk_seq_next {T : Type*} {P : T → Prop} {R : T → T → Prop} {t₀ : T} (h0 : P t₀)
    (h : ∀ t, P t → ∃ t', P t' ∧ R t t') :
    ∃ g : ℕ → T, g 0 = t₀ ∧ ∀ i, P (g i) ∧ R (g i) (g (i + 1)) := by
  let g : ℕ → {t // P t} := fun i => Nat.rec (motive := fun _ => {t // P t})
    ⟨t₀, h0⟩ (fun _ t => ⟨Classical.choose (h t.1 t.2), (Classical.choose_spec (h t.1 t.2)).1⟩) i
  exact ⟨fun i => (g i).1, rfl, fun i => ⟨(g i).2, (Classical.choose_spec (h (g i).1 (g i).2)).2⟩⟩

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
  {dz : Z → Tree (thrSigF 𝔸 Fml S).R Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

theorem proof_shownAt_of_sys_move
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q} {acc : Bool}
    (h : (sys M sem (Env.lazyOf M sem E G Rs F)).move v acc v') :
    ShownAt M sem E G Rs F v.2.2 := by
  obtain ⟨D, σ, q⟩ := v
  obtain ⟨D₁, σ₁, q₁⟩ := v'
  rcases q with x | ⟨x, g⟩
  · rfl
  · cases h with
    | mk _ hmv hmove _ _ =>
      rcases q₁ with x₁ | ⟨x₁, g₁⟩
      · obtain ⟨rfl, -, -, rfl, -⟩ := hmv
        cases hmove with
        | quiet h => exact h.symm
      · exact hmv.elim

theorem proof_shownAt_of_reach
    {a v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (h : (sys M sem (Env.lazyOf M sem E G Rs F)).Reach a v)
    (hv : ShownAt M sem E G Rs F v.2.2) : ShownAt M sem E G Rs F a.2.2 := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact hv
  | head hab _ ih =>
    rcases hab with hs | ⟨acc, hm⟩
    · rw [← proof_sys_step_env hs]
      exact ih
    · exact proof_shownAt_of_sys_move hm

theorem proof_backInv_reach (H : BackHyp M sem E own G)
    {u v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hR : (sys M sem (Env.lazyOf M sem E G Rs F)).Reach u v) :
    ∀ gh₀ : BkGh 𝔸,
    (∀ w, (sys M sem (Env.lazyOf M sem E G Rs F)).Reach u w → w.2.1.out = FMap.empty) →
    (∀ w, (sys M sem (Env.lazyOf M sem E G Rs F)).Reach u w → SafeActs M w.2.1) →
    ShownAt M sem E G Rs F v.2.2 →
    Known (Env.lazyOf M sem E G Rs F) u.1 u.2.1 u.2.2 →
    BackInvAt M sem E own G Rs F (u, gh₀) →
    ∃ gh : BkGh 𝔸, BackInvAt M sem E own G Rs F (v, gh) := by
  induction hR using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun gh₀ _ _ _ _ hI => ⟨gh₀, hI⟩
  | @head a b hab hbc ih =>
    intro gh₀ hout hsafe hsh hK hI
    have hab' : (sys M sem (Env.lazyOf M sem E G Rs F)).Reach a b := Relation.ReflTransGen.single hab
    obtain ⟨gh₁, htr⟩ : ∃ gh₁, (bkSys M sem (Env.lazyOf M sem E G Rs F)).tr (a, gh₀) (b, gh₁) := by
      rcases hab with hs | ⟨acc, hm⟩
      · obtain ⟨gh₁, hs'⟩ := proof_bkStep_of_step a b gh₀ hs
        exact ⟨gh₁, Or.inl hs'⟩
      · exact ⟨gh₀, Or.inr ⟨acc, hm, rfl⟩⟩
    have hIb : BackInvAt M sem E own G Rs F (b, gh₁) :=
      backInvOk H (a, gh₀) (b, gh₁) htr hK (proof_shownAt_of_reach (hab'.trans hbc) hsh)
        (proof_shownAt_of_reach hbc hsh) (hsafe a (Sys.Reach.refl _)) (hout a (Sys.Reach.refl _))
        (hout b hab') hI
    exact ih gh₁ (fun w h => hout w (hab'.trans h)) (fun w h => hsafe w (hab'.trans h)) hsh
      (Known.reach H.w1 hab' hK) hIb

theorem proof_back_path_gh (H : BackHyp M sem E own G)
    (hdz : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ z, dz (π • z) = π • dz z)
    {u v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hR : (sys M sem (Env.lazyOf M sem E G Rs F)).Reach u v) :
    ∀ gh₀ : BkGh 𝔸,
    (∀ w, (sys M sem (Env.lazyOf M sem E G Rs F)).Reach u w → w.2.1.out = FMap.empty) →
    (∀ w, (sys M sem (Env.lazyOf M sem E G Rs F)).Reach u w → SafeActs M w.2.1) →
    ShownAt M sem E G Rs F v.2.2 →
    Known (Env.lazyOf M sem E G Rs F) u.1 u.2.1 u.2.2 →
    BackInvAt M sem E own G Rs F (u, gh₀) →
    PrAt bs (lzOf v.2.2) →
    PrAt bs (lzOf u.2.2) ∧
      ∀ (D' : Finset 𝔸) (σ' : Cfg 𝔸 S W Fml Y) (x' : LibSt 𝔸 S W Fml Y E.Q),
        LzBackT M sem E F dz bs gh₀ u.1 u.2.1 ((Env.lazyOf M sem E G Rs F).part u.2.2) (lzOf u.2.2)
          D' σ' x' →
        ∃ (gh : BkGh 𝔸) (D'' : Finset 𝔸) (σ'' : Cfg 𝔸 S W Fml Y) (x'' : LibSt 𝔸 S W Fml Y E.Q),
          (sys M sem (Env.liberal M sem E F)).Reach (D', σ', x') (D'', σ'', x'') ∧
          LzBackT M sem E F dz bs gh v.1 v.2.1 ((Env.lazyOf M sem E G Rs F).part v.2.2)
            (lzOf v.2.2) D'' σ'' x'' ∧
          BackInvAt M sem E own G Rs F (v, gh) := by
  induction hR using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro gh₀ _ _ _ _ hI hpr
    exact ⟨hpr, fun D' σ' x' hB => ⟨gh₀, D', σ', x', Sys.Reach.refl _, hB, hI⟩⟩
  | @head a b hab hbc ih =>
    intro gh₀ hout hsafe hshv hK hI hpr
    have hab' : (sys M sem (Env.lazyOf M sem E G Rs F)).Reach a b := Relation.ReflTransGen.single hab
    have hRb : ∀ w, (sys M sem (Env.lazyOf M sem E G Rs F)).Reach b w →
        (sys M sem (Env.lazyOf M sem E G Rs F)).Reach a w := fun w h => hab'.trans h
    have hKb : Known (Env.lazyOf M sem E G Rs F) b.1 b.2.1 b.2.2 := Known.reach H.w1 hab' hK
    have houta := hout a (Sys.Reach.refl _)
    have houtb := hout b hab'
    have hsha : ShownAt M sem E G Rs F a.2.2 := proof_shownAt_of_reach (hab'.trans hbc) hshv
    have hshb : ShownAt M sem E G Rs F b.2.2 := proof_shownAt_of_reach hbc hshv
    obtain ⟨gh₁, htr, hcase⟩ : ∃ gh₁, (bkSys M sem (Env.lazyOf M sem E G Rs F)).tr (a, gh₀) (b, gh₁) ∧
        ((bkSys M sem (Env.lazyOf M sem E G Rs F)).step (a, gh₀) (b, gh₁) ∨
          ∃ acc, (sys M sem (Env.lazyOf M sem E G Rs F)).move a acc b ∧ gh₁ = gh₀) := by
      rcases hab with hs | ⟨acc, hm⟩
      · obtain ⟨gh₁, hs'⟩ := proof_bkStep_of_step a b gh₀ hs
        exact ⟨gh₁, Or.inl hs', Or.inl hs'⟩
      · exact ⟨gh₀, Or.inr ⟨acc, hm, rfl⟩, Or.inr ⟨acc, hm, rfl⟩⟩
    have hIb : BackInvAt M sem E own G Rs F (b, gh₁) :=
      backInvOk H (a, gh₀) (b, gh₁) htr hK hsha hshb (hsafe a (Sys.Reach.refl _)) houta houtb hI
    obtain ⟨hprb, hrun⟩ := ih gh₁ (fun w h => hout w (hRb w h)) (fun w h => hsafe w (hRb w h))
      hshv hKb hIb hpr
    refine ⟨?_, fun D' σ' x' hB => ?_⟩
    · rcases bk_tr_cases htr houta with he | ⟨B, N, l, acc, hm, hl⟩
      · have he' : b.2.2 = a.2.2 := he
        rw [he'] at hprb
        exact hprb
      · exact PrAt.of_move hm hl (BackInv.bdWait hI) hprb
    · have hfin : ∀ D₁ σ₁ x₁, (sys M sem (Env.liberal M sem E F)).Reach (D', σ', x') (D₁, σ₁, x₁) →
          LzBackT M sem E F dz bs gh₁ b.1 b.2.1 ((Env.lazyOf M sem E G Rs F).part b.2.2)
            (lzOf b.2.2) D₁ σ₁ x₁ →
          ∃ (gh : BkGh 𝔸) (D'' : Finset 𝔸) (σ'' : Cfg 𝔸 S W Fml Y) (x'' : LibSt 𝔸 S W Fml Y E.Q),
            (sys M sem (Env.liberal M sem E F)).Reach (D', σ', x') (D'', σ'', x'') ∧
            LzBackT M sem E F dz bs gh v.1 v.2.1 ((Env.lazyOf M sem E G Rs F).part v.2.2)
              (lzOf v.2.2) D'' σ'' x'' ∧
            BackInvAt M sem E own G Rs F (v, gh) := by
        intro D₁ σ₁ x₁ h1 hB1
        obtain ⟨gh, D'', σ'', x'', h2, hB2, hI2⟩ := hrun D₁ σ₁ x₁ hB1
        exact ⟨gh, D'', σ'', x'', h1.trans h2, hB2, hI2⟩
      rcases hcase with hs | ⟨acc, hm, hg⟩
      · obtain ⟨D₁, σ₁, x₁, hB1, hmv⟩ := backStepOk H hdz a.1 a.2.1 a.2.2 gh₀ (b, gh₁) D' σ' x' hB hI
          hK hsha hs (hsafe a (Sys.Reach.refl _)) houta houtb hprb hIb
        exact hfin D₁ σ₁ x₁ (Sys.Reach.move (hmv false fun h => Bool.noConfusion h)) hB1
      · subst gh₁
        obtain ⟨D₁, σ₁, x₁, hB1, hd⟩ := backMoveOk H hdz a.1 a.2.1 a.2.2 gh₀ acc b D' σ' x' hB hI hK
          hm houta houtb hprb hIb hshb
        refine hfin D₁ σ₁ x₁ ?_ hB1
        rcases hd with ⟨-, he⟩ | ⟨h, -⟩ | h
        · simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl, rfl⟩ := he
          exact Sys.Reach.refl _
        · exact Sys.Reach.step h
        · exact Sys.Reach.move h

theorem proof_back_seq_reach (hS : BackStepOk M sem E dz own G Rs F bs)
    (hM : BackMoveOk M sem E dz own G Rs F bs)
    {f : ℕ → (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) × BkGh 𝔸}
    (htr : ∀ i, (bkSys M sem (Env.lazyOf M sem E G Rs F)).tr (f i) (f (i + 1)))
    (hout : ∀ i, (f i).1.2.1.out = FMap.empty) (hsafe : ∀ i, SafeActs M (f i).1.2.1)
    (hpr : ∀ i, PrAt bs (lzOf (f i).1.2.2))
    (hK : ∀ i, Known (Env.lazyOf M sem E G Rs F) (f i).1.1 (f i).1.2.1 (f i).1.2.2)
    (hsh : ∀ i, ShownAt M sem E G Rs F (f i).1.2.2)
    (hInv : ∀ i, BackInvAt M sem E own G Rs F (f i))
    {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q}
    (h0 : LzBackT M sem E F dz bs (f 0).2 (f 0).1.1 (f 0).1.2.1
      ((Env.lazyOf M sem E G Rs F).part (f 0).1.2.2) (lzOf (f 0).1.2.2) D' σ' x') :
    ∀ i, ∃ t : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q,
      (sys M sem (Env.liberal M sem E F)).Reach (D', σ', x') t ∧
      LzBackT M sem E F dz bs (f i).2 (f i).1.1 (f i).1.2.1
        ((Env.lazyOf M sem E G Rs F).part (f i).1.2.2) (lzOf (f i).1.2.2) t.1 t.2.1 t.2.2 := by
  intro i
  induction i with
  | zero => exact ⟨(D', σ', x'), Sys.Reach.refl _, h0⟩
  | succ i ih =>
    obtain ⟨⟨D₀, σ₀, x₀⟩, hr, hB⟩ := ih
    have hInvi := hInv i
    have hKi := hK i
    have hshi := hsh i
    have hsafei := hsafe i
    have houti := hout i
    have htri := htr i
    generalize hfi : f i = v at hInvi hKi hshi hsafei houti htri hB
    obtain ⟨⟨D, σ, q⟩, gh⟩ := v
    rcases htri with hs | ⟨acc, hm, hg⟩
    · obtain ⟨D'', σ'', x'', hB', hmv⟩ := hS D σ q gh (f (i + 1)) D₀ σ₀ x₀ hB hInvi hKi hshi hs
        hsafei houti (hout (i + 1)) (hpr (i + 1)) (hInv (i + 1))
      exact ⟨(D'', σ'', x''), hr.trans (Sys.Reach.move (hmv false fun h => Bool.noConfusion h)), hB'⟩
    · have hInv' := hInv (i + 1)
      have hsh' := hsh (i + 1)
      have hpr' := hpr (i + 1)
      have hout' := hout (i + 1)
      generalize hfi' : f (i + 1) = v' at hInv' hsh' hpr' hout' hm hg ⊢
      obtain ⟨s', gh'⟩ := v'
      dsimp only at hg hm
      subst gh'
      obtain ⟨D'', σ'', x'', hB', hd⟩ := hM D σ q gh acc s' D₀ σ₀ x₀ hB hInvi hKi hm houti hout'
        hpr' hInv' hsh'
      refine ⟨(D'', σ'', x''), hr.trans ?_, hB'⟩
      rcases hd with ⟨-, he⟩ | ⟨h, -⟩ | h
      · rw [he]
        exact Sys.Reach.refl _
      · exact Sys.Reach.step h
      · exact Sys.Reach.move h

theorem proof_back_live_from (hS : BackStepOk M sem E dz own G Rs F bs)
    (hM : BackMoveOk M sem E dz own G Rs F bs)
    {f : ℕ → (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) × BkGh 𝔸}
    (htr : ∀ i, (bkSys M sem (Env.lazyOf M sem E G Rs F)).tr (f i) (f (i + 1))) (j : ℕ)
    (hlv : ∀ i, ∃ k, i ≤ k ∧ ((bkSys M sem (Env.lazyOf M sem E G Rs F)).step (f k) (f (k + 1)) ∨
      (bkSys M sem (Env.lazyOf M sem E G Rs F)).move (f k) true (f (k + 1))))
    (hF : ∀ i, j ≤ i → F (lzOf (f i).1.2.2).env.env)
    (hout : ∀ i, (f i).1.2.1.out = FMap.empty) (hsafe : ∀ i, SafeActs M (f i).1.2.1)
    (hpr : ∀ i, PrAt bs (lzOf (f i).1.2.2))
    (hK : ∀ i, Known (Env.lazyOf M sem E G Rs F) (f i).1.1 (f i).1.2.1 (f i).1.2.2)
    (hsh : ∀ i, ShownAt M sem E G Rs F (f i).1.2.2)
    (hInv : ∀ i, BackInvAt M sem E own G Rs F (f i))
    {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q}
    (h0 : LzBackT M sem E F dz bs (f 0).2 (f 0).1.1 (f 0).1.2.1
      ((Env.lazyOf M sem E G Rs F).part (f 0).1.2.2) (lzOf (f 0).1.2.2) D' σ' x') :
    ∃ t : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q,
      (sys M sem (Env.liberal M sem E F)).Reach (D', σ', x') t ∧ F t.2.2.env ∧
      (SSA.V6807f849.Sys.live (sys M sem (Env.liberal M sem E F))).Inf t := by
  obtain ⟨t, hr, hB⟩ := proof_back_seq_reach hS hM htr hout hsafe hpr hK hsh hInv h0 j
  refine ⟨t, hr, ?_, ?_⟩
  · rw [hB.env_eq]
    exact hF j le_rfl
  · have hadd : ∀ i, j + (i + 1) = j + i + 1 := fun i => by omega
    have hlive := back_live_of hS hM (f := fun i => f (j + i))
      (fun i => by rw [hadd]; exact htr (j + i))
      (fun i => by
        obtain ⟨k, hk, hs⟩ := hlv (j + i)
        refine ⟨k - j, by omega, ?_⟩
        have e1 : j + (k - j) = k := by omega
        have e2 : j + (k - j + 1) = k + 1 := by omega
        rw [e1, e2]
        exact hs)
      (fun i => hF (j + i) (by omega)) (fun i => hout (j + i)) (fun i => hsafe (j + i))
      (fun i => hpr (j + i)) (fun i => hK (j + i)) (fun i => hsh (j + i)) (fun i => hInv (j + i))
      (D' := t.1) (σ' := t.2.1) (x' := t.2.2) (by simpa using hB)
    exact hlive

theorem proof_back_steps_live (H : BackHyp M sem E own G)
    (hdz : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ z, dz (π • z) = π • dz z)
    {f : ℕ → Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hst : ∀ i, (sys M sem (Env.lazyOf M sem E G Rs F)).step (f i) (f (i + 1)))
    (hinl : ∃ y, (f 0).2.2 = Sum.inl y) (hF : F (lzOf (f 0).2.2).env.env)
    (hout : ∀ i, (f i).2.1.out = FMap.empty) (hsafe : ∀ i, SafeActs M (f i).2.1)
    (hK : Known (Env.lazyOf M sem E G Rs F) (f 0).1 (f 0).2.1 (f 0).2.2) {gh : BkGh 𝔸}
    (hI : BackInvAt M sem E own G Rs F (f 0, gh)) (hpr : PrAt bs (lzOf (f 0).2.2))
    {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q}
    (h0 : LzBackT M sem E F dz bs gh (f 0).1 (f 0).2.1
      ((Env.lazyOf M sem E G Rs F).part (f 0).2.2) (lzOf (f 0).2.2) D' σ' x') :
    (SSA.V6807f849.Sys.live (sys M sem (Env.liberal M sem E F))).Inf (D', σ', x') := by
  have hq : ∀ i, (f i).2.2 = (f 0).2.2 := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => exact (proof_sys_step_env (hst i)).trans ih
  have hreach : ∀ i, (sys M sem (Env.lazyOf M sem E G Rs F)).Reach (f 0) (f i) := by
    intro i
    induction i with
    | zero => exact Sys.Reach.refl _
    | succ i ih => exact ih.tail (Or.inl (hst i))
  let g : ℕ → BkGh 𝔸 := fun i => Nat.rec (motive := fun _ => BkGh 𝔸) gh
    (fun i gi => Classical.choose (proof_bkStep_of_step (sem := sem) (f i) (f (i + 1)) gi (hst i))) i
  have hgs : ∀ i, (bkSys M sem (Env.lazyOf M sem E G Rs F)).step (f i, g i) (f (i + 1), g (i + 1)) :=
    fun i => Classical.choose_spec (proof_bkStep_of_step (sem := sem) (f i) (f (i + 1)) (g i) (hst i))
  have htr : ∀ i, (bkSys M sem (Env.lazyOf M sem E G Rs F)).tr (f i, g i) (f (i + 1), g (i + 1)) :=
    fun i => Or.inl (hgs i)
  have hK' : ∀ i, Known (Env.lazyOf M sem E G Rs F) (f i).1 (f i).2.1 (f i).2.2 :=
    fun i => Known.reach H.w1 (hreach i) hK
  have hsh : ∀ i, ShownAt M sem E G Rs F (f i).2.2 := by
    intro i
    rw [hq i]
    obtain ⟨y, hy⟩ := hinl
    rw [hy]
    rfl
  have hInv := backInv_of_seq (f := fun i => (f i, g i)) (backInvOk H) htr (fun i => hout i) hK'
    hsh hsafe hI
  exact back_live_of (backStepOk H hdz) (backMoveOk H hdz) (f := fun i => (f i, g i)) htr
    (fun i => ⟨i, le_rfl, Or.inl (hgs i)⟩) (fun i => by show F (lzOf (f i).2.2).env.env; rw [hq i]; exact hF)
    (fun i => hout i) hsafe (fun i => by show PrAt bs (lzOf (f i).2.2); rw [hq i]; exact hpr)
    hK' hsh hInv h0

theorem BackInvAt.proof_lzFG {v : (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) × BkGh 𝔸}
    (hI : BackInvAt M sem E own G Rs F v) (hF : F (lzOf v.1.2.2).env.env) :
    LzFG F G (lzOf v.1.2.2) := by
  obtain ⟨s, hGs, -, hs, hsw⟩ := BackInv.libFix hI
  exact ⟨hF, hGs.trans hs, Finset.disjoint_of_subset_left hGs hsw⟩

theorem proof_bk_lib_move_env (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    {o o' : LibSt 𝔸 S W Fml Y E.Q} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Y} {acc : Bool}
    (h : (Env.liberal M sem E F).move o B N l acc o') (hF : F o.env) : o'.env = o.env := by
  rcases h with ⟨h, -⟩ | ⟨h, -, -⟩
  · cases h <;> rfl
  · generalize ha : (o.pool, o.prod, o.env) = a at h
    generalize ha' : (o'.pool, o'.prod, o'.env) = a' at h
    cases h with
    | env hm _ _ _ =>
      cases ha
      exact (hstuck _ hF _ _ _ _ _ hm).elim
    | take hm _ _ _ _ =>
      cases ha
      exact (hstuck _ hF _ _ _ _ _ hm).elim

theorem proof_bk_bsEnv_env {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
    {E₁ : SSA.Pool.Env 𝔸 W Fml Y} {P : E₁.Q → Bool → E₁.Q → Prop}
    (hP : ∀ q B N l acc q', E₁.move q B N l acc q' → P q acc q')
    {a a' : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E₁.Q} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Y}
    {acc : Bool} (h : BsEnv sem E₁ a B N l acc a') : P a.2.2 acc a'.2.2 := by
  cases h with
  | env hm _ _ _ => exact hP _ _ _ _ _ _ hm
  | take hm _ _ _ _ => exact hP _ _ _ _ _ _ hm

theorem proof_bk_lzThr_env {E₁ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₁.Q] {G' : Finset 𝔸}
    {x x' : LzSt 𝔸 S W Fml Y E₁.Q} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z}
    (h : LzThr M sem E₁ G' Rs x B N l x') : x'.env = x.env := by
  cases h <;> rfl

theorem proof_bk_lzPub_env {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {Z : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] [Nominal 𝔸 Z]
    {E₁ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₁.Q]
    {x x' : LzSt 𝔸 S W Fml Y E₁.Q} {l : MvLbl 𝔸 W Fml Z} (h : LzPub sem E₁ x l x') :
    x'.env = x.env := by
  cases h <;> rfl

theorem proof_bk_rest_env (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    {x x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z}
    {acc : Bool}
    (h : (SSA.Ve2a996fe.SC.Pool.Env.rest M sem (Env.liberal M sem E F) G (fun q => q.free) Rs (fun x => F x.env)).move
      x B N l acc x')
    (hF : F x.env.env) : x'.env.env = x.env.env := by
  obtain ⟨hc, -, -, -, -⟩ := h
  rcases hc with ⟨ht, -, -⟩ | ⟨hp, -⟩ | ⟨l₀, -, hbs, -⟩
  · rw [proof_bk_lzThr_env ht]
  · rw [proof_bk_lzPub_env hp]
  · exact proof_bk_bsEnv_env (P := fun (o : LibSt 𝔸 S W Fml Y E.Q) _ (o' : LibSt 𝔸 S W Fml Y E.Q) =>
      F o.env → o'.env = o.env) (fun _ _ _ _ _ _ hm hF => proof_bk_lib_move_env hstuck hm hF) hbs hF

theorem proof_bk_rest_marked (hmk : ∀ q B N l q', ¬ E.move q B N l true q')
    (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    {x x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z}
    (h : (SSA.Ve2a996fe.SC.Pool.Env.rest M sem (Env.liberal M sem E F) G (fun q => q.free) Rs (fun x => F x.env)).move
      x B N l true x') : F x'.env.env := by
  obtain ⟨hc, -, -, -, -⟩ := h
  rcases hc with ⟨ht, hacc, -⟩ | ⟨-, -, -, hacc, -⟩ | ⟨l₀, -, hbs, -⟩
  · rw [proof_bk_lzThr_env ht]
    exact hacc rfl
  · exact Bool.noConfusion hacc
  · refine proof_bk_bsEnv_env (P := fun (_ : LibSt 𝔸 S W Fml Y E.Q) acc (o' : LibSt 𝔸 S W Fml Y E.Q) =>
      acc = true → F o'.env) ?_ hbs rfl
    intro o B N l acc o' hm hacc
    subst hacc
    rcases hm with ⟨hl, hF⟩ | ⟨hb, -, -⟩
    · rw [proof_bk_lib_move_env hstuck (Or.inl ⟨hl, hF⟩) (hF rfl)]
      exact hF rfl
    · exact proof_bk_bsEnv_env (P := fun _ acc _ => acc = true → F o'.env)
        (fun _ _ _ _ _ _ hm hacc => by subst hacc; exact (hmk _ _ _ _ _ hm).elim) hb rfl

theorem proof_bk_lzBd_fg (hFeq : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q))
    {x y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {l : MvLbl 𝔸 W Fml Z}
    (h : LzBd x l y) (hI : LzFG F G x) : LzFG F G y := by
  have key : ∀ (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) (w u : 𝔸), w ∈ x.wait →
      u ∉ x.seen → LzFG F G x → LzFG F G (x.bind w u) := by
    rintro x w u hw hu ⟨h1, h2, h3⟩
    have hfix : ∀ a ∈ G, FinPerm.swap w u a = a := fun a ha =>
      FinPerm.swap_apply_of_ne_of_ne (fun e => Finset.disjoint_left.1 h3 ha (e ▸ hw))
        (fun e => hu (e ▸ h2 ha))
    refine ⟨hFeq _ hfix _ h1, ?_, ?_⟩
    · intro a ha
      show a ∈ x.seen.map (FinPerm.swap w u).toEmbedding
      rw [Finset.mem_map]
      exact ⟨a, h2 ha, hfix a ha⟩
    · rw [Finset.disjoint_left]
      intro a ha hw'
      have h' := Finset.mem_of_mem_erase hw'
      rw [Finset.mem_map] at h'
      obtain ⟨b, hb, e⟩ := h'
      have hba : b = a := (FinPerm.swap w u).injective (e.trans (hfix a ha).symm)
      exact Finset.disjoint_left.1 h3 ha (hba ▸ hb)
  induction h with
  | one hw _ hs _ => exact key _ _ _ hw (LzBd.one_not_seen hs) hI
  | more _ hw _ hs ih => exact key _ _ _ hw (LzBd.one_not_seen hs) ih

theorem proof_bk_sys_tr_F (hFeq : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q))
    (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    {w w' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (h : (sys M sem (Env.lazyOf M sem E G Rs F)).tr w w') (hI : LzFG F G (lzOf w.2.2)) :
    F (lzOf w'.2.2).env.env := by
  rcases h with hs | ⟨acc, hm⟩
  · rw [proof_sys_step_env hs]
    exact hI.1
  · cases hm with
    | @mk D σ σ' q q' B N l z hfit hmE hmv hfits hd =>
      rcases q with x | ⟨x, g⟩ <;> rcases q' with x' | ⟨x', g'⟩
      · have hm : (SSA.Ve2a996fe.SC.Pool.Env.rest M sem (Env.liberal M sem E F) G (fun q => q.free) Rs
            (fun x => F x.env)).move x B N l acc x' := hmE
        show F x'.env.env
        rw [proof_bk_rest_env hstuck hm hI.1]
        exact hI.1
      · obtain ⟨y₀, hbd, hm, -⟩ := hmE
        have hy := proof_bk_lzBd_fg hFeq hbd hI
        show F x'.env.env
        rw [proof_bk_rest_env hstuck hm hy.1]
        exact hy.1
      · obtain ⟨rfl, -⟩ := hmE
        exact hI.1
      · exact hmE.elim

theorem proof_bk_sys_marked_F (hmk : ∀ q B N l q', ¬ E.move q B N l true q')
    (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    {w w' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (h : (sys M sem (Env.lazyOf M sem E G Rs F)).move w true w') :
    F (lzOf w'.2.2).env.env := by
  cases h with
  | @mk D σ σ' q q' B N l z hfit hmE hmv hfits hd =>
    rcases q with x | ⟨x, g⟩ <;> rcases q' with x' | ⟨x', g'⟩
    · exact proof_bk_rest_marked hmk hstuck hmE
    · obtain ⟨y₀, -, hm, -⟩ := hmE
      exact proof_bk_rest_marked hmk hstuck hm
    · obtain ⟨-, -, -, -, h⟩ := hmE
      exact Bool.noConfusion h
    · exact hmE.elim

end

end SSA.V76b54c82.SC.Pool
