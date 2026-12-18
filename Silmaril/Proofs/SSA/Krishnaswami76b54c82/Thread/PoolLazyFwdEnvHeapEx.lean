module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyBack.Defs
public import Silmaril.SSA.KrishnaswamiForwardHeap.Thread.PoolLazyFwdHeapInvA.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdEnvHeapEx
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt markHeld stripTok)
open _root_.SSA.V2a3fbcd1.SC.Pool (BackPool LzSt bdPerm lib_part_supports supp_fst_subset_part)
open _root_.SSA.V30ccd958.SC.Pool (FLx FLx.fam FLx.rst FLx.tbl FLx.toR FRx FRx.fam FRx.ph FRx.r0 FRx.rho
  FRx.tbl FRx.toL FUsed fhi_rstL fhi_tblL fhi_tblR)
open _root_.SSA.V35c1ddb8 (BigJoin.of_image BigJoin.transfer)
open _root_.SSA.V35c1ddb8.SC.Pool (BackTbl Cfg.part_tok_fst FMap.smul_val_fix Proph bigJoin_fst)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.Vc314fd3e.SC.Pool (LibSt.noFree LzSt.noFree RoundPool)
open _root_.SSA.Ve2a996fe.SC.Pool (BackInv)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)
open _root_.SSA.Ve4af7af9.SC.Pool (slotTblEnv)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_bigJoin_of_fst_snd {ι : Type*} [DecidableEq ι] {f : ι → Part 𝔸 W Fml} {s : Finset ι}
    {h : W} {t : Tok 𝔸 Fml} (h1 : BigJoin (fun i => (f i).1) s h)
    (h2 : BigJoin (fun i => (f i).2) s t) : BigJoin f s (h, t) := by
  induction h1 generalizing t with
  | empty =>
    rw [BigJoin.empty_iff.1 h2]
    exact BigJoin.empty
  | @insert i s r x hi _ hj ih =>
    obtain ⟨r2, hr2, hj2⟩ := h2.take (Finset.mem_insert_self i s)
    rw [Finset.erase_insert hi] at hr2
    exact BigJoin.insert hi (ih hr2) ⟨hj, hj2⟩

theorem proof_fwdHeapEx {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
    {own : W → Finset 𝔸} {G : Finset 𝔸} {F : E.Q → Prop} {τz : Zr → Z}
    (H : BackHyp M sem E own G) {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {D s : Finset 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {σa : Cfg 𝔸 S W Fml Zr}
    {σl : Cfg 𝔸 S W Fml Z} {ρa : Cfg 𝔸 S W Fml Y} {gL' ga' za zl : Part 𝔸 W Fml}
    (hP : Proph pre x) (hPool : BackPool (bdPerm pre) σl x ρa)
    (hTbl : BackTbl (bdPerm pre) ∅ σl x (ρa.withTbl σa.toTbl)) (hnil : ρa.toTbl = Tbl.nil)
    (hInv : BackInv (Q := E.Q) sem own G gh D σl (LzSt.noFree x) ((Env.liberal M sem E F).part x.env)
      (E.part x.env.env))
    (hR : RoundPool τz σa σl)
    (htok : gL'.2 = ((Env.liberal M sem E F).part x.env).2)
    (hs : Supports (↑s : Set 𝔸) gL') (hsfix : ∀ a ∈ s, bdPerm pre a = a)
    (hga : BigJoin (ρa.part gL') ρa.slots ga') (hfa : FitsAt sem σa ga' za)
    (hfl : FitsAt sem σl (shown x) zl) :
    ∃ p' : Part 𝔸 W Fml, BigJoin (x.pool.part gL') x.pool.slots p' ∧ p'.2 = x.prod.2 ∧
      ∃ zl' : Part 𝔸 W Fml, zl'.2 = zl.2 ∧ FitsAt sem σl (shown { x with prod := p' }) zl' := by
  classical
  set ρ := bdPerm pre with hρ
  set gL := (Env.liberal M sem E F).part x.env with hgL
  set A : Finset (Slot 𝔸) := ∅ with hAdef
  have hA : Slot.env ∉ A := Finset.notMem_empty _
  have hAg : ∀ i ∈ A, σa.part ga' i = σl.part (shown x) i := fun i hi =>
    absurd hi (Finset.notMem_empty i)

  have prodOk : BigJoin (x.pool.part gL) x.pool.slots x.prod := hInv.prodOk
  have libFix : ∃ s : Finset 𝔸, G ⊆ s ∧ Supports (↑s : Set 𝔸) (LibSt.noFree x.env) ∧ s ⊆ x.seen ∧
      Disjoint s x.wait := hInv.libFix
  have ownWait : Disjoint (x.pool.lk.dom ∪ x.pool.th.dom) x.wait := hInv.ownWait
  have seenPool : Supports (↑x.seen : Set 𝔸) x.pool := hInv.seenPool
  have seenProd : Supports (↑x.seen : Set 𝔸) x.prod := hInv.seenProd
  have noOwn : Disjoint (own x.prod.1) x.wait := hInv.noOwn
  have parkHeap : x.park.1 = emp := hInv.parkHeap
  have privApart : Disjoint x.priv (σl.lk.dom ∪ σl.th.dom) := hInv.privApart
  have cpLk : ∀ ℓ R r, x.pool.lk.val ℓ = some (R, .free r) → ℓ ∉ x.priv →
      σl.lk.val ℓ = some (R, .held) := hInv.cpLk
  have deadLk : ∀ ℓ ∈ x.park.2.2.1.dom, ℓ ∉ x.pool.lk.dom ∧ ∃ R, σl.lk.val ℓ = some (R, .held) :=
    hInv.deadLk
  have cpTh : ∀ a ∈ x.pool.th.dom, a ∉ x.priv → a ∉ σl.pool.dom ∧ a ∉ x.pool.pool.dom ∧
      ∃ Q p, x.pool.th.val a = some (Q, .stopped p) ∧
        (σl.th.val a = none ∨ σl.th.val a = some (Q, .running)) := hInv.cpTh
  have deadTh : ∀ a ∈ x.park.2.1.dom, a ∉ x.pool.th.dom ∧ ∃ Q, σl.th.val a = some (Q, .running) :=
    hInv.deadTh
  clear hInv

  obtain ⟨s0, -, hs0, hs0seen, hs0w⟩ := libFix
  have hs0' : Supports (↑s0 : Set 𝔸) gL := lib_part_supports (o := (LibSt.noFree x.env)) hs0
  have hρgL : ρ • gL = gL := hP.fix_smul hs0' hs0seen hs0w
  have hρgL' : ρ • gL' = gL' := hs _ fun a ha => hsfix a ha
  have hTsupp := Tbl.supports_iff.1 (Cfg.supports_iff.1 seenPool).1
  have hfixL : ∀ ℓ ∈ x.pool.lk.dom, ρ ℓ = ℓ := fun ℓ hℓ =>
    hP.fix (FMap.dom_subset_of_supports hTsupp.1 hℓ)
      (Finset.disjoint_left.1 ownWait (Finset.mem_union_left _ hℓ))
  have hfixT : ∀ a ∈ x.pool.th.dom, ρ a = a := fun a ha =>
    hP.fix (FMap.dom_subset_of_supports hTsupp.2 ha)
      (Finset.disjoint_left.1 ownWait (Finset.mem_union_right _ ha))
  have hlk : ∀ ℓ, (ρ • x.pool).lk.val ℓ = (x.pool.lk.val ℓ).map (ρ • ·) :=
    FMap.smul_val_fix hfixL
  have hth : ∀ a, (ρ • x.pool).th.val a = (x.pool.th.val a).map (ρ • ·) :=
    FMap.smul_val_fix hfixT
  obtain ⟨r₀, ph, hr₀, hph, hrest'⟩ := hPool.rest
  have hr0 : (ρ • r₀).1 = ((ρ • x.pool).part gL' .rest).1 := by
    show ρ • r₀.1 = ρ • x.pool.rest.1
    have := hr₀.1
    rw [parkHeap] at this
    rw [join_func this (join_emp _)]
  obtain ⟨rl, hrl⟩ : ∃ rl : 𝔸 → Prop, ∀ ℓ, rl ℓ ↔ ∃ e0, x.pool.lk.val ℓ = some e0 ∧
    (ℓ ∈ x.priv ∨ e0.2.isHeld = false) := ⟨_, fun _ => Iff.rfl⟩

  have hsplitA : σa.slots = σa.slots.filter (fun i => slotTblEnv i) ∪
      σa.slots.filter (fun i => ¬ slotTblEnv i) := (Finset.filter_union_filter_not_eq _ _).symm
  obtain ⟨er, hN, her, hNa, hj⟩ := (hsplitA ▸ hfa.prod).split
    (Finset.disjoint_filter_filter_not _ _ _)
  have her' : BigJoin (σa.part ga') ((σa.slots.filter fun i => slotTblEnv i) \ A) er := by
    rw [hAdef, Finset.sdiff_empty]; exact her
  have hj' : Join hN.1 er.1 za.1 := (join_comm hj).1

  set TA := ((σa.slots.filter fun i => slotTblEnv i) \ A).erase .env with hTA
  set TL := ((σl.slots.filter fun i => slotTblEnv i) \ A).erase .env with hTL
  set Fp := (x.pool.th.dom.filter fun a => a ∉ x.priv ∧ a ∉ σl.th.dom).image (fun a => ρ a)
    with hFp
  set ext : Finset (FRx 𝔸) := ({FRx.r0} ∪ Fp.image FRx.ph) ∪
    (ρa.slots.erase .rest).image FRx.rho with hext
  set tR : Finset (FRx 𝔸) := TA.image FRx.tbl ∪ (if Slot.env ∈ A then ∅ else ext) with htR
  set RS := (ρ • x.pool).slots.filter fun k => Slot.env ∉ A ∨ FUsed x.priv σl.th.dom rl k
    with hRS
  set sL : Finset (FLx 𝔸) := TL.image FLx.tbl ∪ RS.image FLx.rst with hsL
  set Fr : FRx 𝔸 → W := FRx.fam (fun i => (σa.part ga' i).1) (fun i => (ρa.part gL' i).1)
    (ρ • r₀).1 (fun a => ((ρ • x.pool).part gL' (.ent a)).1) with hFr
  set Fl : FLx 𝔸 → W := FLx.fam (fun i => (σl.part (shown x) i).1)
    (fun i => ((ρ • x.pool).part gL' i).1) with hFl
  have mem_tbl : ∀ k, k ∉ A → k ≠ .env → k ∈ σa.slots → slotTblEnv k = true → FRx.tbl k ∈ tR :=
    fun k h1 h2 h3 h4 => by
      simp only [tR, TA, Finset.mem_union, Finset.mem_image, Finset.mem_erase, Finset.mem_sdiff,
        Finset.mem_filter]
      exact Or.inl ⟨k, ⟨h2, ⟨h3, h4⟩, h1⟩, rfl⟩
  have mem_rho : Slot.env ∉ A → ∀ k, k ≠ .rest → k ∈ ρa.slots → FRx.rho k ∈ tR :=
    fun hA k h1 h2 => by
      rw [htR, ite_eq_right hA]
      simp only [ext, Finset.mem_union, Finset.mem_image, Finset.mem_erase]
      exact Or.inr (Or.inr ⟨k, ⟨h1, h2⟩, rfl⟩)
  have mem_r0 : Slot.env ∉ A → FRx.r0 ∈ tR := fun hA => by
    rw [htR, ite_eq_right hA]
    simp [ext]
  have mem_ph : Slot.env ∉ A → ∀ a ∈ x.pool.th.dom, a ∉ x.priv → a ∉ σl.th.dom → FRx.ph a ∈ tR :=
    fun hA a ha h1 h2 => by
      rw [htR, ite_eq_right hA]
      simp only [ext, Finset.mem_union, Finset.mem_image]
      exact Or.inr (Or.inl (Or.inr ⟨a, Finset.mem_image.2
        ⟨a, Finset.mem_filter.2 ⟨ha, h1, h2⟩, hfixT a ha⟩, rfl⟩))
  have mem_tblL : ∀ k, k ∉ A → k ≠ .env → k ∈ σl.slots → slotTblEnv k = true → FLx.tbl k ∈ sL :=
    fun k h1 h2 h3 h4 => by
      simp only [sL, TL, Finset.mem_union, Finset.mem_image, Finset.mem_erase, Finset.mem_sdiff,
        Finset.mem_filter]
      exact Or.inl ⟨k, ⟨h2, ⟨h3, h4⟩, h1⟩, rfl⟩
  have mem_rst : ∀ k ∈ (ρ • x.pool).slots, (Slot.env ∉ A ∨ FUsed x.priv σl.th.dom rl k) →
      FLx.rst k ∈ sL := fun k h1 h2 => by
    simp only [sL, RS, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
    exact Or.inr ⟨k, ⟨h1, h2⟩, rfl⟩

  have h1 : ∀ i ∈ sL, Fl i = emp ∨ (FLx.toR x.priv σl.th.dom i ∈ tR ∧
      FRx.toL x.priv x.pool.th.dom σl.th.dom rl (FLx.toR x.priv σl.th.dom i) = i ∧
      Fr (FLx.toR x.priv σl.th.dom i) = Fl i) := by
    intro i hi
    simp only [sL, TL, RS, Finset.mem_union, Finset.mem_image, Finset.mem_erase, Finset.mem_sdiff,
      Finset.mem_filter] at hi
    rcases hi with ⟨k, ⟨hke, ⟨hks, hkt⟩, hkA⟩, rfl⟩ | ⟨k, ⟨hk, hkeep⟩, rfl⟩
    · exact fhi_tblL hTbl privApart cpLk deadLk cpTh deadTh hlk hth mem_tbl (fun _ => rfl)
        (fun _ => rfl) rl hrl k hkA hke hks hkt
    · exact fhi_rstL hPool hTbl privApart cpLk cpTh hlk hth hAg mem_tbl mem_rho mem_r0 mem_ph
        (fun _ => rfl) (fun _ => rfl) hr0 (fun _ => rfl) (fun _ => rfl) rl hrl k hk hkeep
  have h3 : ∀ j ∈ tR, Fr j = emp ∨
      (FRx.toL x.priv x.pool.th.dom σl.th.dom rl j ∈ sL ∧
        FLx.toR x.priv σl.th.dom (FRx.toL x.priv x.pool.th.dom σl.th.dom rl j) = j ∧
        Fr j = Fl (FRx.toL x.priv x.pool.th.dom σl.th.dom rl j)) := by
    intro j hj
    rw [htR, Finset.mem_union] at hj
    rcases hj with hj | hj
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hj
      simp only [TA, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_filter] at hk
      obtain ⟨hke, ⟨hks, hkt⟩, hkA⟩ := hk
      exact fhi_tblR hTbl hlk hth rl hrl mem_tblL mem_rst (fun _ => rfl) (fun _ => rfl)
        (fun _ => rfl) k hkA hke hks hkt
    · rw [ite_eq_right hA] at hj
      simp only [ext, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_erase] at hj
      rcases hj with (rfl | ⟨a, ha, rfl⟩) | ⟨k, ⟨hkr, hk⟩, rfl⟩
      · exact Or.inr ⟨mem_rst _ Cfg.rest_mem_slots (Or.inl hA), rfl, hr0⟩
      · rw [hFp, Finset.mem_image] at ha
        obtain ⟨b, hb, rfl⟩ := ha
        obtain ⟨hbR, hbp, hbs⟩ := Finset.mem_filter.1 hb
        rw [hfixT b hbR]
        have hbd : b ∈ (ρ • x.pool).th.dom := by
          rw [FMap.hdom, hth]
          obtain ⟨e0, he0⟩ := Option.ne_none_iff_exists'.1 ((x.pool.th.hdom b).1 hbR)
          rw [he0]
          exact Option.some_ne_none _
        have hc : ¬ (b ∈ x.priv ∨ b ∈ σl.th.dom) := by tauto
        refine Or.inr ⟨mem_rst _ (Cfg.ent_mem_slots.2 hbd) (Or.inl hA), ?_, rfl⟩
        delta FLx.toR; delta FRx.toL; simp [hc]
      · have hnl : ρa.lk = FMap.empty := congrArg Tbl.lk hnil
        have hnt : ρa.th = FMap.empty := congrArg Tbl.th hnil
        cases k with
        | thr t =>
          have hk' : Slot.thr t ∈ (ρ • x.pool).slots := by
            rw [Cfg.thr_mem_slots, ← hPool.pool]; exact Cfg.thr_mem_slots.1 hk
          refine Or.inr ⟨mem_rst _ hk' (Or.inl hA), rfl, ?_⟩
          show (ρa.part gL' (.thr t)).1 = ((ρ • x.pool).part gL' (.thr t)).1
          simp only [Cfg.part, hPool.pool]
        | tok t => exact Or.inl (Cfg.part_tok_fst _ _ t)
        | out t =>
          have hk' : Slot.out t ∈ (ρ • x.pool).slots := by
            rw [Cfg.out_mem_slots, ← hPool.out]; exact Cfg.out_mem_slots.1 hk
          refine Or.inr ⟨mem_rst _ hk' (Or.inl hA), rfl, ?_⟩
          show (ρa.part gL' (.out t)).1 = ((ρ • x.pool).part gL' (.out t)).1
          simp only [Cfg.part, hPool.out]
        | rest => exact absurd rfl hkr
        | env => exact Or.inr ⟨mem_rst _ Cfg.env_mem_slots (Or.inl hA), rfl, rfl⟩
        | lock ℓ =>
          have := Cfg.lock_mem_slots.1 hk
          rw [hnl] at this
          exact absurd this (Finset.notMem_empty _)
        | ent a =>
          have := Cfg.ent_mem_slots.1 hk
          rw [hnt] at this
          exact absurd this (Finset.notMem_empty _)

  have hR' : BigJoin Fr tR er.1 := by
    have her1 := bigJoin_fst her'
    have hmem : Slot.env ∈ (σa.slots.filter fun i => slotTblEnv i) \ A := by
      exact Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨Cfg.env_mem_slots, rfl⟩, hA⟩
    obtain ⟨a1, ha1, hj1⟩ := her1.take hmem
    obtain ⟨a2, ha2, hj2⟩ := (bigJoin_fst hga).take Cfg.rest_mem_slots
    have hph' := bigJoin_fst (hph.smul ρ (φ := fun a => ρ a) (MulAction.injective ρ)
      (f' := fun a => (ρ • x.pool).part gL' (.ent a)) fun a => by
        have := Cfg.part_smul ρ x.pool gL' (.ent a)
        rw [hρgL'] at this
        exact this)
    have hExt : BigJoin Fr ext ga'.1 := by
      refine BigJoin.union ?_ (BigJoin.union ?_ (BigJoin.singleton Fr FRx.r0)
        (hph'.image FRx.ph (fun _ _ _ _ h => FRx.ph.inj h) Fr fun _ _ => rfl) hrest'.1)
        (ha2.image FRx.rho (fun _ _ _ _ h => FRx.rho.inj h) Fr fun _ _ => rfl) hj2
      · simp [Finset.disjoint_left]
      · simp
    rw [htR, ite_eq_right hA]
    refine BigJoin.union ?_ (ha1.image FRx.tbl (fun _ _ _ _ h => FRx.tbl.inj h) Fr
      fun _ _ => rfl) hExt (join_comm hj1)
    simp [ext, Finset.disjoint_left]

  have hL : BigJoin Fl sL er.1 := BigJoin.transfer (FLx.toR x.priv σl.th.dom)
    (FRx.toL x.priv x.pool.th.dom σl.th.dom rl) h1 h3 hR'
  obtain ⟨c1, c2, hc1, hc2, hc⟩ := hL.split (by
    rw [Finset.disjoint_left]
    rintro _ h1 h2
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨k', -, h⟩ := Finset.mem_image.1 h2
    cases h)
  have hc1' : BigJoin (fun i => (σl.part (shown x) i).1) TL c1 :=
    BigJoin.of_image FLx.tbl (fun _ _ _ _ h => FLx.tbl.inj h) (fun _ _ => rfl) hc1
  have hRS' : RS = (ρ • x.pool).slots := Finset.filter_true_of_mem fun k _ => Or.inl hA
  have hc2' : BigJoin (fun i => ((ρ • x.pool).part gL' i).1) (ρ • x.pool).slots c2 := by
    rw [← hRS']
    exact BigJoin.of_image FLx.rst (fun _ _ _ _ h => FLx.rst.inj h) (fun _ _ => rfl) hc2

  have hpr := Cfg.prod_smul ρ prodOk
  rw [hρgL, ← Cfg.slots_smul] at hpr
  have htk : BigJoin (fun i => ((ρ • x.pool).part gL' i).2) (ρ • x.pool).slots (ρ • x.prod).2 :=
    (bigJoin_snd hpr).congr fun i _ => by
      cases i with
      | env => exact htok.symm
      | _ => rfl
  have hq : BigJoin ((ρ • x.pool).part gL') (ρ • x.pool).slots (c2, (ρ • x.prod).2) :=
    proof_bigJoin_of_fst_snd hc2' htk
  have hinvgL' : ρ⁻¹ • gL' = gL' := inv_smul_eq_iff.2 hρgL'.symm
  refine ⟨ρ⁻¹ • (c2, (ρ • x.prod).2), ?_, ?_, ?_⟩
  · have := Cfg.prod_smul ρ⁻¹ hq
    rwa [← Cfg.slots_smul, inv_smul_smul, hinvgL'] at this
  · show ρ⁻¹ • (ρ • x.prod).2 = x.prod.2
    rw [Prod.smul_snd, inv_smul_smul]

  set p' : Part 𝔸 W Fml := ρ⁻¹ • (c2, (ρ • x.prod).2) with hp'
  have hp'1 : p'.1 = ρ⁻¹ • c2 := rfl
  have hp'2 : p'.2 = x.prod.2 := by
    show ρ⁻¹ • (ρ • x.prod).2 = x.prod.2
    rw [Prod.smul_snd, inv_smul_smul]
  obtain ⟨a', ha', hja'⟩ := hc2'.take (Cfg.env_mem_slots (σ := ρ • x.pool))
  obtain ⟨a'', ha'', hja''⟩ := (bigJoin_fst hpr).take (Cfg.env_mem_slots (σ := ρ • x.pool))
  have haa : a'' = a' := ha''.func (ha'.congr fun i hi => by
    cases i with
    | env => exact absurd rfl (Finset.ne_of_mem_erase hi)
    | _ => rfl)
  have hfix : ∀ b ∈ own c2, ρ⁻¹ b = b := by
    intro b hb
    rcases Finset.mem_union.1 (H.ownJoin _ _ _ hja' hb) with hb | hb
    · exact FinPerm.inv_apply_of_fixes
        (hsfix b (supp_fst_subset_part hs (H.ownSupp _ hb)))
    · rw [← haa] at hb
      have hb2 := H.ownSub _ _ _ (join_comm hja'') hb
      change b ∈ own (ρ • x.prod.1) at hb2
      rw [H.ownEq] at hb2
      obtain ⟨c, hc', rfl⟩ := Finset.mem_map.1 hb2
      have hc'' : ρ c = c := hP.fix (supp_fst_subset_part seenProd (H.ownSupp _ hc'))
        (Finset.disjoint_left.1 noOwn hc')
      show ρ⁻¹ (ρ c) = ρ c
      rw [hc'']
      exact FinPerm.inv_apply_of_fixes hc''
  obtain ⟨m, hm1, hm2⟩ := join_assoc' hj' hc
  obtain ⟨z₁, hz₁⟩ := H.valSwap m c2 za.1 ρ⁻¹ hm2 hfix
  rw [← hp'1] at hz₁
  obtain ⟨bc, hbc, hz⟩ := join_assoc hm1 hz₁

  have hsh : (shown ({ x with prod := p' } : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))) =
      (p'.1, (shown x).2) := by
    show markHeld _ (stripTok x.priv p') = (p'.1, (markHeld _ (stripTok x.priv x.prod)).2)
    simp only [markHeld, stripTok, hp'2]
  set sh' := (shown ({ x with prod := p' } : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))) with hsh'
  have hpne : ∀ i, i ≠ Slot.env → σl.part sh' i = σl.part (shown x) i := by
    intro i hi
    cases i with
    | env => exact absurd rfl hi
    | _ => rfl

  have hTLe : Slot.env ∉ TL := by simp [hTL]
  have hins : insert Slot.env TL = σl.slots.filter fun i => slotTblEnv i := by
    rw [hTL, hAdef, Finset.sdiff_empty]
    exact Finset.insert_erase (Finset.mem_filter.2 ⟨Cfg.env_mem_slots, rfl⟩)
  have hT1 : BigJoin (fun i => (σl.part sh' i).1) (σl.slots.filter fun i => slotTblEnv i) bc := by
    rw [← hins]
    refine BigJoin.insert hTLe (hc1'.congr fun i hi => ?_) ?_
    · rw [hpne i (by rintro rfl; exact hTLe hi)]
    · show Join sh'.1 c1 bc
      rw [hsh]
      exact join_comm hbc

  have hpd : σa.pool.dom = σl.pool.dom := by
    ext t; rw [FMap.mem_dom_iff, FMap.mem_dom_iff, hR.pool t]; cases σa.pool.val t <;> simp
  have hod : σa.out.dom = σl.out.dom := by
    ext t; rw [FMap.mem_dom_iff, FMap.mem_dom_iff, hR.out t]; cases σa.out.val t <;> simp
  have hNs : (σa.slots.filter fun i => ¬ slotTblEnv i) = σl.slots.filter fun i => ¬ slotTblEnv i := by
    ext i
    cases i <;> simp [slotTblEnv, hpd, hod, hR.tok]
  have hN1 : BigJoin (fun i => (σl.part sh' i).1) (σl.slots.filter fun i => ¬ slotTblEnv i) hN.1 := by
    rw [← hNs]
    refine (bigJoin_fst hNa).congr fun i hi => ?_
    have hne : ¬ slotTblEnv i := (Finset.mem_filter.1 hi).2
    cases i with
    | thr t => simp only [Cfg.part, hR.pool t]; cases σa.pool.val t <;> rfl
    | tok t => simp only [Cfg.part, Cfg.tokPart, hR.tok]
    | out t => simp only [Cfg.part, hR.out t]; cases σa.out.val t <;> rfl
    | rest => simp only [Cfg.part, hR.rest]
    | lock ℓ => exact absurd rfl hne
    | ent a => exact absurd rfl hne
    | env => exact absurd rfl hne
  have hH : BigJoin (fun i => (σl.part sh' i).1) σl.slots z₁ := by
    have := BigJoin.union (Finset.disjoint_filter_filter_not σl.slots σl.slots
      (fun i => slotTblEnv i = true)) hT1 hN1 (join_comm hz)
    rwa [Finset.filter_union_filter_not_eq] at this
  have hTk : BigJoin (fun i => (σl.part sh' i).2) σl.slots zl.2 :=
    (bigJoin_snd hfl.prod).congr fun i _ => by
      cases i with
      | env => show (shown x).2 = sh'.2; rw [hsh]
      | _ => rfl
  refine ⟨(z₁, zl.2), rfl, proof_bigJoin_of_fst_snd hH hTk, ?_, hfl.good, hfl.out⟩
  exact ⟨hfl.agree.hdls, hfl.agree.cells, hfl.agree.runs, hfl.agree.stopped⟩

end

end SSA.V76b54c82.SC.Pool
