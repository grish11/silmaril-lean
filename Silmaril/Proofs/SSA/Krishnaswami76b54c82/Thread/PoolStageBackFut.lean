module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyBackPath.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyBackReach.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageFut.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolStageBackFut
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt SafeActs bdPerm lzOf)
open _root_.SSA.V35c1ddb8.SC.Pool (PrAt)
open _root_.SSA.V4648594c.SC.Pool (BkGh Sys.Inf.bk)
open _root_.SSA.V6807f849.SC.Pool (LibOk)
open _root_.SSA.Ve2a996fe.SC.Pool (BackInv BackInvAt BackStart Env.lazyOf ShownAt backInv_of_seq prAt_of_seq shownAt_of_seq)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
  {dz : Z → Tree (thrSigF 𝔸 Fml S).R Y} {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

theorem proof_bk_cfg_atBot_smul {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
    {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)]
    {X : Type u} [Nominal 𝔸 X] (π : FinPerm 𝔸) {σ : Cfg 𝔸 S W Fml X}
    (h : σ.AtBot) : (π • σ).AtBot := by
  obtain ⟨t, p, ht⟩ := h
  refine ⟨π t, π • p, ?_⟩
  rw [Cfg.smul_pool, FMap.smul_val_of_some π ht, Prod.smul_mk, Tree.smul_bot]

theorem LzBackT.proof_atBot_pool {gh : BkGh 𝔸} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {g gL gE : Part 𝔸 W Fml}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y}
    {x' : LibSt 𝔸 S W Fml Y E.Q} (hB : LzBackT M sem E F dz bs gh D σ g x D' σ' x')
    (hI : BackInv sem own G gh D σ x gL gE) (hb : σ.AtBot) : x'.pool.AtBot := by
  obtain ⟨pre, -, -, -, -, hLib, -⟩ := hB
  obtain ⟨t, p, ht⟩ := hb
  have hn : x.env.pool.pool.val t = none := by
    by_contra hne
    obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 hne
    exact Finset.disjoint_left.1 hI.libThr (FMap.mem_dom_of_eq_some he) (FMap.mem_dom_of_eq_some ht)
  refine ⟨t, p, ?_⟩
  rw [hLib.pool t, hn, ht]
  simp [Tree.bot_bind]

theorem LzBackT.proof_atBot_rest {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
    {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {Z : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] [Nominal 𝔸 Z] {M : Machine 𝔸 S W} {E : SSA.Pool.Env 𝔸 W Fml Y}
    [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop} {dz : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    {bs : List (𝔸 × 𝔸)}
    {gh : BkGh 𝔸} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {g : Part 𝔸 W Fml}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y}
    {x' : LibSt 𝔸 S W Fml Y E.Q} (hB : LzBackT M sem E F dz bs gh D σ g x D' σ' x')
    (hb : x.pool.AtBot) : σ'.AtBot := by
  obtain ⟨pre, -, -, hP, -⟩ := hB
  obtain ⟨t, p, ht⟩ := proof_bk_cfg_atBot_smul (bdPerm pre) hb
  exact ⟨t, p, by rw [hP.pool]; exact ht⟩

theorem LzBackT.proof_atBot_old {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
    {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {Z : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] [Nominal 𝔸 Z] {M : Machine 𝔸 S W} {E : SSA.Pool.Env 𝔸 W Fml Y}
    [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop} {dz : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    {bs : List (𝔸 × 𝔸)}
    {gh : BkGh 𝔸} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {g : Part 𝔸 W Fml}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y}
    {x' : LibSt 𝔸 S W Fml Y E.Q} (hB : LzBackT M sem E F dz bs gh D σ g x D' σ' x')
    (hb : x.env.pool.AtBot) : x'.pool.AtBot := by
  obtain ⟨pre, -, -, -, -, hLib, -⟩ := hB
  obtain ⟨t, p, ht⟩ := hb
  exact ⟨t, p, by rw [hLib.pool t, ht]; rfl⟩

theorem proof_back_fut_path (H : BackHyp M sem E own G)
    (hdz : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ z, dz (π • z) = π • dz z)
    {u w : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hR : (sys M sem (Env.lazyOf M sem E G Rs F)).Reach u w) (hinl : ∃ y, w.2.2 = Sum.inl y)
    (hout : ∀ v, (sys M sem (Env.lazyOf M sem E G Rs F)).Reach u v → v.2.1.out = FMap.empty)
    (hsafe : ∀ v, (sys M sem (Env.lazyOf M sem E G Rs F)).Reach u v → SafeActs M v.2.1)
    (hK : Known (Env.lazyOf M sem E G Rs F) u.1 u.2.1 u.2.2)
    (hI : BackInvAt M sem E own G Rs F (u, ⟨∅⟩)) :
    ∃ bs : List (𝔸 × 𝔸), PrAt bs (lzOf u.2.2) ∧ PrAt bs (lzOf w.2.2) ∧
      ∀ (D' : Finset 𝔸) (σ' : Cfg 𝔸 S W Fml Y) (x' : LibSt 𝔸 S W Fml Y E.Q),
        LzBackT M sem E F dz bs ⟨∅⟩ u.1 u.2.1 ((Env.lazyOf M sem E G Rs F).part u.2.2) (lzOf u.2.2)
          D' σ' x' →
        ∃ (gh : BkGh 𝔸) (D'' : Finset 𝔸) (σ'' : Cfg 𝔸 S W Fml Y) (x'' : LibSt 𝔸 S W Fml Y E.Q),
          (sys M sem (Env.liberal M sem E F)).Reach (D', σ', x') (D'', σ'', x'') ∧
          LzBackT M sem E F dz bs gh w.1 w.2.1 ((Env.lazyOf M sem E G Rs F).part w.2.2)
            (lzOf w.2.2) D'' σ'' x'' ∧
          BackInvAt M sem E own G Rs F (w, gh) := by
  have hsh : ShownAt M sem E G Rs F w.2.2 := by
    obtain ⟨y, hy⟩ := hinl
    rw [hy]
    rfl
  obtain ⟨gh, hIw⟩ := backInv_reach H hR ⟨∅⟩ hout hsafe hsh hK hI
  have hprw : PrAt (lzOf w.2.2).bound (lzOf w.2.2) :=
    ⟨[], rfl, ⟨by simp, by simp, by simp, by simp, BackInv.bdWait hIw⟩⟩
  obtain ⟨hpru, hall⟩ := back_path_gh H hdz hR ⟨∅⟩ hout hsafe hsh hK hI hprw
  exact ⟨_, hpru, hprw, hall⟩

theorem proof_back_fut_start_ok {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
    {dz : Z → Tree (thrSigF 𝔸 Fml S).R Y} {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    (H : BackHyp M sem E own G)
    (hdz : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ z, dz (π • z) = π • dz z)
    (hFeq : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q))
    (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    (hmk : ∀ q B N l q', ¬ E.move q B N l true q')
    {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    (hS : BackStart M sem E own G Rs F D σ x)
    (hlo : Disjoint σ.pool.dom x.env.pool.out.dom)
    (hFut : (Sys.Fut (sys M sem (Env.lazyOf M sem E G Rs F))) (lzFQ₀ F) lzBQ₀ (D, σ, Sum.inl x))
    (hout : ∀ v, (sys M sem (Env.lazyOf M sem E G Rs F)).Reach (D, σ, Sum.inl x) v →
      v.2.1.out = FMap.empty)
    (hsafe : ∀ v, (sys M sem (Env.lazyOf M sem E G Rs F)).Reach (D, σ, Sum.inl x) v →
      SafeActs M v.2.1) :
    ∃ (bs : List (𝔸 × 𝔸)) (x' : LibSt 𝔸 S W Fml Y E.Q),
      PrAt bs x ∧
      LzBackT M sem E F dz bs ⟨∅⟩ D σ (shown x) x (D ∪ (bs.map Prod.snd).toFinset)
        ((bdPerm bs • x.pool).withTbl σ.toTbl) x' ∧
      Known (Env.liberal M sem E F) (D ∪ (bs.map Prod.snd).toFinset)
        ((bdPerm bs • x.pool).withTbl σ.toTbl) x' ∧
      x'.free = x.env.free ∪ ((bs.map Prod.snd).toFinset \ D) ∧
      LibOk E G x' ∧
      ∃ v, (sys M sem (Env.liberal M sem E F)).Reach
          (D ∪ (bs.map Prod.snd).toFinset, (bdPerm bs • x.pool).withTbl σ.toTbl, x') v ∧
        F v.2.2.env ∧ LibFut M sem E F v := by
  have hK0 := hS.known
  have hI0 := BackStart.inv H hS
  suffices key : ∃ bs : List (𝔸 × 𝔸), PrAt bs x ∧
      ∀ (D' : Finset 𝔸) (σ' : Cfg 𝔸 S W Fml Y) (x' : LibSt 𝔸 S W Fml Y E.Q),
        LzBackT M sem E F dz bs ⟨∅⟩ D σ (shown x) x D' σ' x' →
        ∃ v, (sys M sem (Env.liberal M sem E F)).Reach (D', σ', x') v ∧
          F v.2.2.env ∧ LibFut M sem E F v by
    obtain ⟨bs, hpr, hall⟩ := key
    obtain ⟨x', hB, hK, hfree, hok⟩ :=
      BackStart.target_ok (hS := hS) H hdz hFeq (hout _ (Sys.Reach.refl _)) hlo hpr
    exact ⟨bs, x', hpr, hB, hK, hfree, hok, hall _ _ _ hB⟩
  rcases hFut with ⟨w, hw, ⟨hinl, hFw⟩, hdiv⟩ | hInf | ⟨w, hw, ⟨hinl, hFw⟩, hbq⟩
  ·
    by_cases hb : ∃ w', (sys M sem (Env.lazyOf M sem E G Rs F)).SReach w w' ∧ w'.2.1.AtBot
    ·
      obtain ⟨w', hsr, hbot⟩ := hb
      have hq : w'.2.2 = w.2.2 := sys_sreach_env hsr
      have hinl' : ∃ y, w'.2.2 = Sum.inl y := by rw [hq]; exact hinl
      obtain ⟨bs, hpr, -, hall⟩ :=
        proof_back_fut_path H hdz (hw.trans hsr.reach) hinl' hout hsafe hK0 hI0
      refine ⟨bs, hpr, fun D' σ' x' hB => ?_⟩
      obtain ⟨gh, D'', σ'', x'', hr, hBw, hIw⟩ := hall D' σ' x' hB
      refine ⟨(D'', σ'', x''), hr, ?_, Or.inr ⟨(D'', σ'', x''), Sys.Reach.refl _,
        Or.inr (LzBackT.proof_atBot_pool hBw hIw hbot)⟩⟩
      show F x''.env
      rw [hBw.env_eq, hq]
      exact hFw
    ·
      push Not at hb
      obtain ⟨f, hf0, hf⟩ := bk_seq_next
        (P := fun s => (sys M sem (Env.lazyOf M sem E G Rs F)).SReach w s ∧
          (sys M sem (Env.lazyOf M sem E G Rs F)).Div s)
        (R := (sys M sem (Env.lazyOf M sem E G Rs F)).step) ⟨Relation.ReflTransGen.refl, hdiv⟩
        (fun s ⟨hs, hd⟩ => by
          rcases hd.unfold with hbt | ⟨s', hst, hd'⟩
          · exact absurd hbt (hb s hs)
          · exact ⟨s', ⟨hs.tail hst, hd'⟩, hst⟩)
      subst hf0
      obtain ⟨bs, hpr, hprw, hall⟩ := proof_back_fut_path H hdz hw hinl hout hsafe hK0 hI0
      refine ⟨bs, hpr, fun D' σ' x' hB => ?_⟩
      obtain ⟨gh, D'', σ'', x'', hr, hBw, hIw⟩ := hall D' σ' x' hB
      have hreach : ∀ i, (sys M sem (Env.lazyOf M sem E G Rs F)).Reach (D, σ, Sum.inl x) (f i) :=
        fun i => hw.trans (hf i).1.1.reach
      refine ⟨(D'', σ'', x''), hr, ?_, Or.inl ?_⟩
      · show F x''.env
        rw [hBw.env_eq]
        exact hFw
      · exact back_steps_live H hdz (f := f) (fun i => (hf i).2) hinl hFw
          (fun i => hout _ (hreach i)) (fun i => hsafe _ (hreach i)) (Known.reach H.w1 hw hK0) hIw
          hprw hBw
  ·
    obtain ⟨f, hf0, htr, hmk'⟩ := (Sys.Inf.bk hInf ⟨∅⟩).exists_seq
    have hreach : ∀ i, (sys M sem (Env.lazyOf M sem E G Rs F)).Reach (D, σ, Sum.inl x) (f i).1 := by
      intro i
      induction i with
      | zero => rw [hf0]; exact Sys.Reach.refl _
      | succ i ih => exact ih.tail (bk_tr_sys (htr i))
    have hout' : ∀ i, (f i).1.2.1.out = FMap.empty := fun i => hout _ (hreach i)
    have hsafe' : ∀ i, SafeActs M (f i).1.2.1 := fun i => hsafe _ (hreach i)
    have hK' : ∀ i, Known (Env.lazyOf M sem E G Rs F) (f i).1.1 (f i).1.2.1 (f i).1.2.2 :=
      fun i => Known.reach H.w1 (hreach i) hK0
    have h0 : ∀ c ∈ (lzOf (f 0).1.2.2).bound,
        c.1 ∉ (lzOf (f 0).1.2.2).wait ∧ c.2 ∉ (lzOf (f 0).1.2.2).wait := by
      rw [hf0]
      exact BackInv.bdWait hI0
    obtain ⟨bs, hpr⟩ := prAt_of_seq htr hout' h0
    have hsh := shownAt_of_seq htr hmk'
    have hInv := backInv_of_seq (backInvOk H) htr hout' hK' hsh hsafe' (by rw [hf0]; exact hI0)
    obtain ⟨j, -, hj⟩ := hmk' 0
    have hFj : F (lzOf (f (j + 1)).1.2.2).env.env := bk_sys_marked_F hmk hstuck hj.1
    have hF : ∀ i, j + 1 ≤ i → F (lzOf (f i).1.2.2).env.env := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base => exact hFj
      | succ i _ ih => exact bk_sys_tr_F hFeq hstuck (bk_tr_sys (htr i)) (BackInvAt.lzFG (hInv i) ih)
    refine ⟨bs, by have := hpr 0; rwa [hf0] at this, fun D' σ' x' hB => ?_⟩
    obtain ⟨t, hr, hFt, hlive⟩ := back_live_from (backStepOk H hdz) (backMoveOk H hdz) htr (j + 1)
      (fun i => by
        obtain ⟨k, hk, hm⟩ := hmk' i
        exact ⟨k, hk, Or.inr hm⟩) hF hout' hsafe' hpr hK' hsh hInv (by rw [hf0]; exact hB)
    exact ⟨t, hr, hFt, Or.inl hlive⟩
  ·
    obtain ⟨bs, hpr, -, hall⟩ := proof_back_fut_path H hdz hw hinl hout hsafe hK0 hI0
    refine ⟨bs, hpr, fun D' σ' x' hB => ?_⟩
    obtain ⟨gh, D'', σ'', x'', hr, hBw, -⟩ := hall D' σ' x' hB
    refine ⟨(D'', σ'', x''), hr, ?_, Or.inr ⟨(D'', σ'', x''), Sys.Reach.refl _, ?_⟩⟩
    · show F x''.env
      rw [hBw.env_eq]
      exact hFw
    · rcases hbq with hb | hb
      · exact Or.inl (LzBackT.proof_atBot_rest hBw hb)
      · exact Or.inr (LzBackT.proof_atBot_old hBw hb)

end

end SSA.V76b54c82.SC.Pool
