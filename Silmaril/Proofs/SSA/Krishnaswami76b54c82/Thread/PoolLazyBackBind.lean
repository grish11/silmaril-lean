module

public import Silmaril.SSA.Krishnaswami.EEC.Sem.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyBackCase.Thms
public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBackBind.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyBackBind
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzBd LzSt LzSt.supports_iff)
open _root_.SSA.V35c1ddb8.SC.Pool (LzBd.made_keeps LzSt.bind_bound LzSt.fresh_of_supp PrAt PrAt.unbind
  bdPerm_append_one map_swap_of_fixes)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.Ve2a996fe.SC.Pool (BackInv.bind_one)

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

theorem LzBack.proof_bind_one
    (hownE : ∀ (π : FinPerm 𝔸) (h : W), own (π • h) = (own h).map π.toEmbedding)
    {gh : BkGh 𝔸} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {g : Part 𝔸 W Fml}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y}
    {x' : LibSt 𝔸 S W Fml Y E.Q} {w u : 𝔸}
    (hB : LzBack M sem E F dz own G bs gh D σ g x D' σ' x')
    (hw : w ∈ x.wait) (hu : ∃ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) x ∧ u ∉ s₀) (huD : u ∈ D)
    (hpr : PrAt bs (x.bind w u)) :
    LzBack M sem E F dz own G bs gh D σ g (x.bind w u) D' σ' x' := by
  obtain ⟨pre, hbs, hP, hPool, hTbl, hLib, hInv, hHeap, hD', hFits⟩ := hB
  obtain ⟨pre₁, hbs₁, hP₁⟩ := hpr
  obtain ⟨huw, hus, -⟩ := LzSt.fresh_of_supp hu
  have hInv' := BackInv.bind_one hownE hInv hw hu huD
  have hbd := LzSt.bind_bound hw hu hP.made

  have hpre : pre = pre₁ ++ [(w, u)] := by
    have h := hbs.symm.trans hbs₁
    rw [hbd, List.append_cons] at h
    exact List.append_cancel_right h
  subst hpre
  have hρ := bdPerm_append_one pre₁ w u
  obtain ⟨s₀, hs₀, hus₀⟩ := hu
  obtain ⟨hs₀pool, -, -, -, hs₀priv, -, -, hs₀park⟩ := LzSt.supports_iff.1 hs₀
  have hfix : ∀ a, a ≠ w → a ≠ u → FinPerm.swap w u a = a := fun a h1 h2 =>
    FinPerm.swap_apply_of_ne_of_ne h1 h2
  have hnu : ∀ {a}, a ∈ s₀ → a ≠ u := fun h e => hus₀ (e ▸ h)
  have hnw : ∀ {a}, a ∉ x.wait → a ≠ w := fun h e => h (e ▸ hw)
  have hdw : ∀ {A : Finset 𝔸} {a}, Disjoint A x.wait → a ∈ A → a ≠ w := fun hd ha =>
    hnw (Finset.disjoint_left.1 hd ha)

  obtain ⟨sσ, hsσ, hdσ⟩ := hInv.conf
  have hσw : ∀ {a}, a ∈ sσ → a ≠ w := fun h e =>
    Finset.disjoint_left.1 hdσ h (Finset.mem_union_left _ (e ▸ hw))
  have hσT := Cfg.supports_tbl hsσ
  have hxT := Cfg.supports_tbl hs₀pool

  have hth : ∀ a ∈ x.pool.th.dom, a ≠ w ∧ a ≠ u := fun a h =>
    ⟨hdw hInv.ownWait (Finset.mem_union_right _ h),
      hnu (FMap.dom_subset_of_supports (Tbl.supports_iff.1 hxT).2 h)⟩
  have hpv : ∀ a ∈ x.priv, a ≠ w ∧ a ≠ u := fun a h => ⟨hdw hInv.privWait h, hnu (hs₀priv h)⟩
  have hpkL : ∀ ℓ ∈ x.park.2.2.1.dom, ℓ ≠ w ∧ ℓ ≠ u := fun ℓ h => by
    obtain ⟨-, R, hR⟩ := hInv.deadLk ℓ h
    exact ⟨hσw (Tbl.supports_lk hσT hR).1, hnu (FMap.dom_subset_of_supports
      (fun π hπ => congrArg (fun q : Part 𝔸 W Fml => q.2.2.1) (hs₀park π hπ)) h)⟩
  have hpkT : ∀ a ∈ x.park.2.1.dom, a ≠ w ∧ a ≠ u := fun a h => by
    obtain ⟨-, Q, hQ⟩ := hInv.deadTh a h
    exact ⟨hσw (Tbl.supports_th hσT hQ).1, hnu (FMap.dom_subset_of_supports
      (fun π hπ => congrArg (fun q : Part 𝔸 W Fml => q.2.1) (hs₀park π hπ)) h)⟩
  obtain ⟨sL, hGs, hsL, hsLseen, hsLw⟩ := hInv.libFix
  have hfixL : ∀ a ∈ sL, FinPerm.swap w u a = a := fun a h =>
    hfix a (hdw hsLw h) (fun e => hus (e ▸ hsLseen h))
  have hyenv : (x.bind w u).env = x.env := hsL _ fun a h => hfixL a h
  have hthd : (x.bind w u).pool.th.dom = x.pool.th.dom := map_swap_of_fixes hth
  have hpriv : (x.bind w u).priv = x.priv := map_swap_of_fixes hpv
  have hparkL : (x.bind w u).park.2.2.1.dom = x.park.2.2.1.dom := map_swap_of_fixes hpkL
  have hparkT : (x.bind w u).park.2.1.dom = x.park.2.1.dom := map_swap_of_fixes hpkT
  refine ⟨pre₁, hbs₁, hP₁, ?_, ?_, ?_, ?_, ?_, hD', hFits⟩
  ·
    obtain ⟨r₀, ph, hj1, hbj, hj2⟩ := hPool.rest
    refine ⟨?_, ?_, ?_, FinPerm.swap w u • r₀, FinPerm.swap w u • ph, NomSepAlg.join_smul _ hj1,
      ?_, ?_⟩
    · rw [hPool.pool, hρ, mul_smul]; rfl
    · rw [hPool.tok, hρ, mul_smul]; rfl
    · rw [hPool.out, hρ, mul_smul]; rfl
    · have h := BigJoin.smul (FinPerm.swap w u) (φ := FinPerm.swap w u) (FinPerm.injective _)
        (f' := fun a => (((x.bind w u).pool.th.val a).map fun e => e.2.part).getD emp)
        (fun a => by
          show (((FinPerm.swap w u • x.pool.th).val (FinPerm.swap w u a)).map
            fun e => e.2.part).getD emp = _
          rw [FMap.smul_val_apply]
          cases x.pool.th.val a with
          | none => exact (NomSepAlg.smul_emp _).symm
          | some e =>
            obtain ⟨Q, e⟩ := e
            cases e with
            | running => exact (NomSepAlg.smul_emp _).symm
            | stopped p => rfl) hbj
      convert h using 2
      rw [hthd, hpriv]
      refine (Eq.trans (Finset.image_congr (g := id) fun a ha => ?_) Finset.image_id).symm
      have ha' := (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).1
      exact hfix a (hth a ha').1 (hth a ha').2
    · rw [hρ, mul_smul, mul_smul] at hj2
      exact hj2
  ·
    refine ⟨fun ℓ => ?_, fun a => ?_⟩
    · have h := hTbl.lk ℓ
      rw [hρ, mul_smul] at h
      rw [hpriv, hparkL]
      exact h
    · have h := hTbl.th a
      rw [hρ, mul_smul] at h
      rw [hpriv, hparkT]
      exact h
  ·
    rw [hyenv]
    have hUD : ((pre₁ ++ [(w, u)]).map Prod.snd).toFinset \ D =
        (pre₁.map Prod.snd).toFinset \ D := by
      ext a
      simp only [Finset.mem_sdiff, List.mem_toFinset, List.map_append, List.mem_append,
        List.map_cons, List.map_nil, List.mem_singleton]
      constructor
      · rintro ⟨h | h, hD⟩
        · exact ⟨h, hD⟩
        · exact absurd (by rw [h]; exact huD) hD
      · rintro ⟨h, hD⟩
        exact ⟨Or.inl h, hD⟩
    obtain ⟨hf1, hf2, hf3⟩ := hLib.free
    exact { hLib with free := ⟨hf1, by rw [← hUD]; exact hf2, by rw [← hUD]; exact hf3⟩ }
  · exact hInv'
  ·
    intro h z hj
    obtain ⟨z', hz'⟩ := hHeap h z hj
    rw [hρ, mul_smul] at hz'
    exact ⟨z', hz'⟩

theorem LzBack.proof_bind
    (hownE : ∀ (π : FinPerm 𝔸) (h : W), own (π • h) = (own h).map π.toEmbedding)
    {gh : BkGh 𝔸} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {g : Part 𝔸 W Fml}
    {x y₀ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {l : MvLbl 𝔸 W Fml Z}
    {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q}
    (hB : LzBack M sem E F dz own G bs gh D σ g x D' σ' x')
    (hbd : LzBd x l y₀) (hgiven : l.given ⊆ D) (hpr : PrAt bs y₀) :
    LzBack M sem E F dz own G bs gh D σ g y₀ D' σ' x' := by
  have hmade : ∀ c ∈ x.bound, c.1 ∉ x.wait ∧ c.2 ∉ x.wait := by
    obtain ⟨_, _, hP, -⟩ := hB
    exact hP.made
  induction hbd with
  | one hw hgu hs _ => exact LzBack.proof_bind_one hownE hB hw hs (hgiven hgu) hpr
  | more h hw hgu hs ih =>
    exact LzBack.proof_bind_one hownE
      (ih hgiven (PrAt.unbind hw hs (LzBd.made_keeps h hmade) hpr)) hw hs (hgiven hgu) hpr

end

end SSA.V76b54c82.SC.Pool
