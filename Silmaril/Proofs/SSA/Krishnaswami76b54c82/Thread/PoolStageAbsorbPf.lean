module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageAbsorb.Thms
public import Silmaril.SSA.KrishnaswamiDetThruAll.Thread.DetThruSeq.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolStageAbsorbPf
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt.supports_iff tk)
open _root_.SSA.V2a3fbcd1.SC.Pool (bdPerm bdPerm_apply_of)
open _root_.SSA.V2e3b0cdc.SC.Pool (LibJoin)
open _root_.SSA.Vb0560279.SC.Pool (Cfg.idle Cfg.smul_idle)
open _root_.SSA.Ve2a996fe.SC.Pool (LzThr.cont_start)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem proof_abs_split_idle {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)]
    {X : Type u} {σ ρ : Cfg 𝔸 S W Fml X} (h : Split σ ρ Cfg.idle) : σ = ρ := by
  have hm : ∀ {β : Type u} {m m₁ : FMap 𝔸 β}, Mix m m₁ FMap.empty → m = m₁ := by
    intro β m m₁ hm
    refine FMap.ext_val (funext fun a => ?_)
    rcases hm a with ⟨e, -⟩ | ⟨e, e'⟩
    · exact e
    · rw [e, e']
      rfl
  have h1 := hm h.pool
  have h2 := hm h.tok
  have h3 := hm h.out
  have h4 : σ.rest = ρ.rest := join_func h.rest (join_emp ρ.rest)
  have h5 := h.tbl
  obtain ⟨T, p, k, o, r⟩ := σ
  obtain ⟨T', p', k', o', r'⟩ := ρ
  simp only at h1 h2 h3 h4 h5
  subst h1 h2 h3 h4 h5
  rfl

theorem proof_abs_mix_shift {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸]
    {β : Type u} {m m₁ m₂ m₁' m₂' : FMap 𝔸 β} (h : Mix m m₁ m₂)
    (h' : ∀ a, (m₁'.val a = m₁.val a ∧ m₂'.val a = m₂.val a) ∨
      (m₁'.val a = none ∧ m₂'.val a = (m₂.val a).orElse fun _ => m₁.val a)) :
    Mix m m₁' m₂' := by
  intro a
  rcases h' a with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e1, e2]
    exact h a
  · refine Or.inr ⟨?_, e1⟩
    rw [e2]
    rcases h a with ⟨f1, f2⟩ | ⟨f1, f2⟩
    · rw [f2, f1]
      rfl
    · rw [f1, f2]
      cases m₂.val a <;> rfl

theorem proof_abs_one_eq {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)]
    {X : Type u} (T : Tbl 𝔸 W Fml) (t : 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X)
    (p : Part 𝔸 W Fml) (o : Option Fml) :
    (((Cfg.idle : Cfg 𝔸 S W Fml X).setThr t c p).putTok t o).withTbl T = Cfg.one T t c p o := by
  have e1 : (FMap.empty : FMap 𝔸 (Tree (thrSigF 𝔸 Fml S).R X × Part 𝔸 W Fml)).insert t (c, p) =
      FMap.single t (c, p) := FMap.ext_val (funext fun a => by
    by_cases ha : a = t
    · subst ha
      simp
    · simp [ha])
  cases o with
  | none =>
    have e2 : (FMap.empty : FMap 𝔸 Fml).erase t = FMap.empty := FMap.ext_val (funext fun a => by
      by_cases ha : a = t
      · subst ha
        simp
      · simp [ha])
    simp only [Cfg.idle, Cfg.setThr, Cfg.putTok, Cfg.withTbl, Cfg.one, tokOne, e1, e2]
  | some Q =>
    have e2 : (FMap.empty : FMap 𝔸 Fml).insert t Q = FMap.single t Q := FMap.ext_val (funext fun a => by
      by_cases ha : a = t
      · subst ha
        simp
      · simp [ha])
    simp only [Cfg.idle, Cfg.setThr, Cfg.putTok, Cfg.withTbl, Cfg.one, tokOne, e1, e2]

theorem proof_abs_supports_one {X : Type u} [Nominal 𝔸 X] {s₀ : Finset 𝔸} {ρ : Cfg 𝔸 S W Fml X} {t : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} (h : Supports (↑s₀ : Set 𝔸) ρ)
    (ht : ρ.pool.val t = some (c, p)) :
    Supports (↑s₀ : Set 𝔸) (Cfg.one ρ.toTbl t c p (ρ.tok.val t)) := by
  obtain ⟨h1, h2, h3⟩ := Cfg.supports_thr h ht
  exact Cfg.supports_iff.2 ⟨(Cfg.supports_tbl h : Supports (↑s₀ : Set 𝔸) ρ.toTbl),
    FMap.supports_single (Finset.mem_coe.2 h1) (supports_pair h2 (supports_iff_supp.2 h3)),
    FMap.supports_empty, fun π _ => NomSepAlg.smul_emp π,
    supports_tokOne (Finset.mem_coe.2 h1) fun Q hQ => supports_iff_supp.2 (Cfg.supports_tok h hQ).2⟩

theorem proof_absorbOk {J₀ : Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
    {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'} :
    AbsorbOk M sem J₀ J' sd c c' τ := by
  intro _hU E _ own G F _hH _hsd _hFeq D σ σ' g z₀ o sn B s z r tk x₁ bs x' j u₁ s₁ π₁ m₁
    hPS _hPO _hg hFz hm hmv _hfit hBd _hKl hout hPr hBT hKx hfree hLib hBR hJ
  obtain ⟨-, u, -, hpool, henv, hwait, -, hbd, -, hseen, -, -⟩ := LzThr.cont_start hm

  generalize hsh : (shown x₁) = g' at hmv
  generalize hl : (MvLbl.cont s z r tk : MvLbl 𝔸 W Fml (Y ⊕ A')) = l at hmv
  cases hmv with
  | quiet => cases hl
  | node => cases hl
  | cont ho _ _ =>
  cases hl

  obtain ⟨pre, hbs, hPh, -, -, hBL, -, -, hFit⟩ := hBT
  rw [hbd, List.append_nil] at hbs
  subst hbs
  rw [henv] at hBL hfree

  obtain ⟨τ₁, ρ₁, hUr, hPr₁, hJr, hids⟩ := hBR
  obtain ⟨D₀, σu, o₀⟩ := u₁
  rcases hJr with ⟨hsp, -, -, hD₀, -⟩
  have hσu := proof_abs_split_idle hsp
  subst σu

  have hsm : s ∈ σ.out.dom := FMap.mem_dom_of_eq_some ho
  have hσs : σ.pool.val s = none := FMap.not_mem_dom_iff.1 fun h =>
    Finset.disjoint_left.1 hFz.out h hsm
  have hσo : ∀ a, a ≠ s → σ.out.val a = none := by
    intro a ha
    have := congrArg (fun m : FMap 𝔸 _ => m.val a) hout
    simpa [Cfg.dropOut, Cfg.dropTok, ha] using this
  have hρtbl : ρ₁.toTbl = σ.toTbl := hPr₁.tbl.trans hUr.tbl
  have hρrest : ρ₁.rest = σ.rest := hPr₁.rest.trans hUr.rest
  have hρtok : ρ₁.tok = σ.tok := hPr₁.tok.trans hUr.tok
  have hρs : ρ₁.pool.val s = some (Tree.go c' z, r) := by
    obtain ⟨z', p', h1, -, h3, -⟩ := hUr.pend s hsm
    rw [ho] at h1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1)
    obtain ⟨c'', hc'', hb⟩ := hPr₁.thr h3
    rw [hc'', show c'' = Tree.go c' z from hb.trans (Tree.ret_bind _ _)]
  have hρa : ∀ a, a ≠ s → ρ₁.pool.val a =
      (σ.pool.val a).map fun e => (Tree.bind e.1 (Tree.go c'), e.2) := by
    intro a ha
    have haP : a ∉ σ.out.dom := fun h => (FMap.mem_dom_iff.1 h).elim fun _ e => by
      rw [hσo a ha] at e
      cases e
    rw [← (hUr.same a haP).1]
    rcases hPr₁.pool a with ⟨e1, e2⟩ | ⟨x, y, e1, e2, hr, hy⟩
    · rw [e1, e2]
      rfl
    · rw [e1, e2]
      obtain ⟨y1, y2⟩ := y
      simp only at hr hy
      subst hr hy
      rfl
  have hτo : ∀ a, τ₁.out.val a = none := by
    intro a
    by_cases ha : a = s
    · subst ha
      exact (hUr.pend _ hsm).choose_spec.choose_spec.2.2.2
    · have haP : a ∉ σ.out.dom := fun h => (FMap.mem_dom_iff.1 h).elim fun _ e => by
        rw [hσo a ha] at e
        cases e
      rw [(hUr.same a haP).2, hσo a ha]
  have hρo : ∀ a, ρ₁.out.val a = none := by
    intro a
    rcases hPr₁.out a with ⟨-, e⟩ | ⟨x, y, e1, -, -⟩
    · exact e
    · rw [hτo a] at e1
      cases e1

  have hT : (Cfg.one ((σ.dropOut s).dropTok s).toTbl s (Tree.go c' z) r (σ.tok.val s) :
      Cfg 𝔸 S W Fml Y) = Cfg.one ρ₁.toTbl s (Tree.go c' z) r (ρ₁.tok.val s) := by
    rw [hρtbl, hρtok]
    rfl
  rw [hT]

  have hDσ : Supports (↑D : Set 𝔸) σ := hPS.known.pool
  obtain ⟨hsD, -, hrD⟩ := Cfg.supports_out hDσ ho
  have htkD : supp (𝔸 := 𝔸) (σ.tok.val s) ⊆ D := supp_subset fun π hπ => by
    rw [Cfg.smul_tok_val, hDσ π hπ, hπ s (Finset.mem_coe.2 hsD)]
  have hnm : (MvLbl.cont s z r (σ.tok.val s) : MvLbl 𝔸 W Fml (Y ⊕ A')).names =
      {s} ∪ (supp z ∪ (supp r ∪ supp (σ.tok.val s))) := rfl
  have hfix : ∀ a, a ∈ D →
      a ∈ (MvLbl.cont s z r (σ.tok.val s) : MvLbl 𝔸 W Fml (Y ⊕ A')).names → bdPerm bs a = a := by
    intro a ha hn
    refine bdPerm_apply_of (fun b hb e => ?_) (fun b hb e => ?_)
    · have h1 : b.1 ∈ B := hwait ▸ hPh.wait b hb
      exact Finset.disjoint_left.1 hBd h1 (Finset.mem_union_left _ (e ▸ ha))
    · refine hPh.seen b hb ?_
      rw [hseen, e]
      exact Finset.mem_union_right _ hn
  have hπs : bdPerm bs s = s := hfix s hsD (by rw [hnm]; simp)
  have hπr : bdPerm bs • r = r := supp_supports (𝔸 := 𝔸) r _ fun a ha =>
    hfix a (hrD (Finset.mem_coe.1 ha)) (by rw [hnm]; simp [Finset.mem_coe.1 ha])
  have hπk : bdPerm bs • σ.tok.val s = σ.tok.val s := supp_supports (𝔸 := 𝔸) (σ.tok.val s) _
    fun a ha => hfix a (htkD (Finset.mem_coe.1 ha)) (by rw [hnm]; simp [Finset.mem_coe.1 ha])
  have e0 : bdPerm bs • (⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ :
      Cfg 𝔸 S W Fml Y) = Cfg.idle := Cfg.smul_idle _
  rw [hpool, Cfg.smul_putTok, Cfg.smul_setThr, e0, hπs, hπr, hπk, proof_abs_one_eq] at hFit
  have hFit' : Fits sem (Cfg.one σ.toTbl s (Tree.go c' z) r (σ.tok.val s))
      ((Env.liberal M sem E F).part x') := fits_one_iff.1 hFit
  rw [← hρtbl, ← hρtok] at hFit'

  have hb := hJ.base.base
  have hDD' : D ⊆ D ∪ B ∪ supp z₀.1 ∪ (bs.map Prod.snd).toFinset ∪ j := fun a ha => by
    simp [ha]
  have hD''D' : D ∪ B ∪ supp z₀.1 ∪ (bs.map Prod.snd).toFinset ⊆
      D ∪ B ∪ supp z₀.1 ∪ (bs.map Prod.snd).toFinset ∪ j := Finset.subset_union_left
  have hKρ : Supports (↑D₀ : Set 𝔸) ρ₁ := hb.knownS.pool

  obtain ⟨s1, hs1D, hGs1, hs1ρ, -, -, hs1f⟩ := hJ.base.freeX
  obtain ⟨s2, hs2p, hs2e, hs2f⟩ := hLib.conf
  obtain ⟨hD''p, -, hD''e, -, -⟩ := LibSt.supports_iff.1 hKx.state
  have hfreeX : ∃ s₀ : Finset 𝔸, s₀ ⊆ D ∪ B ∪ supp z₀.1 ∪ (bs.map Prod.snd).toFinset ∪ j ∧
      G ⊆ s₀ ∧ Supports (↑s₀ : Set 𝔸) (Cfg.one ρ₁.toTbl s (Tree.go c' z) r (ρ₁.tok.val s)) ∧
      Supports (↑s₀ : Set 𝔸) x'.pool ∧ Supports (↑s₀ : Set 𝔸) x'.env ∧ Disjoint s₀ x'.free := by
    refine ⟨s1 ∪ (s2 ∩ (D ∪ B ∪ supp z₀.1 ∪ (bs.map Prod.snd).toFinset)), ?_,
      hGs1.trans Finset.subset_union_left,
      (proof_abs_supports_one hs1ρ hρs).mono (Finset.coe_subset.2 Finset.subset_union_left),
      (hs2p.inter hD''p).mono (Finset.coe_subset.2 Finset.subset_union_right),
      (hs2e.inter hD''e).mono (Finset.coe_subset.2 Finset.subset_union_right), ?_⟩
    · exact Finset.union_subset ((hs1D.trans hD₀).trans hDD')
        (Finset.inter_subset_right.trans hD''D')
    · rw [hfree]
      refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_right.2 ⟨hs1f, ?_⟩,
        (hs2f.mono_left Finset.inter_subset_left).mono_right (by rw [hfree])⟩
      refine Finset.disjoint_left.2 fun a ha h => ?_
      exact (Finset.mem_sdiff.1 h).2 (by simp [hD₀ (hs1D ha)])

  have hxp : ∀ a, x'.pool.pool.val a = (o.pool.pool.val a).orElse fun _ =>
      (σ.pool.val a).map fun e => (Tree.bind e.1 (Tree.go c'), e.2) := hBL.pool
  have hxk : ∀ a, x'.pool.tok.val a = (o.pool.tok.val a).orElse fun _ =>
      (σ.tok.erase s).val a := hBL.tok
  have hxps : x'.pool.pool.val s = o.pool.pool.val s := by
    rw [hxp, hσs]
    cases o.pool.pool.val s <;> rfl
  have hxks : x'.pool.tok.val s = o.pool.tok.val s := by
    rw [hxk, FMap.val_erase_self]
    cases o.pool.tok.val s <;> rfl
  have hpriv' : x'.priv = o.priv := by rw [hBL.priv, Finset.union_empty]
  have hsρ : s ∈ ρ₁.pool.dom := FMap.mem_dom_of_eq_some hρs
  have hrest : x'.pool.rest = m₁.rest := by
    have h1 := hb.mg.rest
    rw [hρrest] at h1
    exact join_func (join_comm hBL.rest) h1
  refine ⟨π₁, m₁, ⟨⟨LibJoin.mk hb.fixG ?_ hb.pool ?_ hFit' ?_ ?_ ?_ hb.knownT ?_ ?_,
    hfreeX, ?_⟩, ?_, ?_⟩⟩
  ·
    refine ⟨proof_abs_mix_shift hb.mg.pool fun a => ?_, proof_abs_mix_shift hb.mg.tok fun a => ?_,
      proof_abs_mix_shift hb.mg.out fun a => Or.inl ⟨by rw [hρo a]; rfl, by rw [hBL.out]⟩, ?_,
      fun ℓ => ?_, fun a => ?_⟩
    · by_cases ha : a = s
      · subst ha
        refine Or.inl ⟨?_, hxps⟩
        simp [Cfg.one, hρs]
      · refine Or.inr ⟨by simp [Cfg.one, ha], ?_⟩
        rw [hxp, hρa a ha]
    · by_cases ha : a = s
      · subst ha
        exact Or.inl ⟨tokOne_val_self _ _, hxks⟩
      · refine Or.inr ⟨?_, ?_⟩
        · show (tokOne s (ρ₁.tok.val s)).val a = none
          cases ρ₁.tok.val s with
          | none => rfl
          | some Q => exact FMap.val_single_of_ne ha Q
        · rw [hxk, FMap.val_erase_of_ne _ ha, hρtok]
    · show Join emp x'.pool.rest m₁.rest
      rw [hrest]
      exact join_comm (join_emp _)
    · rw [hb.mg.lk ℓ, hpriv', hBL.lk ℓ]
      simp [Cfg.one]
    · rw [hb.mg.th a, hpriv', hBL.th a]
      simp [Cfg.one]
  · rw [hBL.env]
    exact hb.env
  · rw [hBL.env]
    exact hb.fitM
  · rw [hBL.env]
    exact hBL.prod
  · exact ⟨hb.knownS.env.mono (hD₀.trans hDD'),
      (proof_abs_supports_one hKρ hρs).mono (Finset.coe_subset.2 (hD₀.trans hDD')),
      hKx.state.mono (Finset.coe_subset.2 hD''D')⟩
  · obtain ⟨s', -, -, h1, h2, h3, h4⟩ := hfreeX
    exact ⟨s', h1, h2, h3, h4⟩
  · refine ⟨hLib.old.1, ?_⟩
    rw [hpriv']
    exact hb.old.2
  ·
    rw [hpriv']
    refine Finset.disjoint_left.2 fun a ha h => ?_
    have has : a = s := by simpa [Cfg.one] using h
    subst has
    exact Finset.disjoint_left.1 hJ.base.privIds ha (Finset.mem_union_left _ hsρ)
  ·
    intro zz hz a Q hQ ha hth p hp
    rw [hpriv'] at ha ⊢
    rw [hBL.env] at hz
    exact hJ.loose zz hz a Q hQ ha hth p hp
  ·
    refine ⟨Finset.disjoint_left.2 fun a ha h => ?_, Finset.disjoint_left.2 fun a ha h => ?_⟩
    · have hk : a = s ∧ a ∈ ρ₁.tok.dom := by
        change a ∈ (tokOne s (ρ₁.tok.val s)).dom at ha
        cases e : ρ₁.tok.val s with
        | none =>
          rw [e] at ha
          simp [tokOne] at ha
        | some Q =>
          rw [e] at ha
          have has : a = s := by simpa [tokOne] using ha
          subst has
          exact ⟨rfl, FMap.mem_dom_of_eq_some e⟩
      obtain ⟨rfl, hk⟩ := hk
      refine Finset.disjoint_left.1 hJ.tokApart.1 hk ?_
      rcases Finset.mem_union.1 h with h | h
      · refine Finset.mem_union_left _ ?_
        obtain ⟨b, e⟩ := FMap.mem_dom_iff.1 h
        rw [hxps] at e
        exact FMap.mem_dom_of_eq_some e
      · exact Finset.mem_union_right _ (by rw [← hBL.out]; exact h)
    · have has : a = s := by simpa [Cfg.one] using h
      subst has
      obtain ⟨b, e⟩ := FMap.mem_dom_iff.1 ha
      rw [hxks] at e
      exact Finset.disjoint_left.1 hJ.tokApart.2 (FMap.mem_dom_of_eq_some e)
        (Finset.mem_union_left _ hsρ)

end

end SSA.V76b54c82.SC.Pool
