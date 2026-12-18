module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyBackLem.Thms
public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBackHeap.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyBackHeap
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt stripTok)
open _root_.SSA.V2a3fbcd1.SC.Pool (BackPool LzSt bdPerm lib_part_supports)
open _root_.SSA.V35c1ddb8 (BigJoin.transfer)
open _root_.SSA.V35c1ddb8.SC.Pool (BackTbl Cfg.part_tok_fst FMap.smul_val_fix LIx LIx.fam Proph RIx
  RIx.fam bigJoin_fst)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.V6807f849.SC.Pool (heap_rst)
open _root_.SSA.V6807f849.SC.Pool.LIx (toR)
open _root_.SSA.V6807f849.SC.Pool.RIx (toL)
open _root_.SSA.Ve2a996fe.SC.Pool (BackInv heap_cover_tgt)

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

theorem proof_heap_src {Q : Type u} [MulAction (FinPerm 𝔸) Q] {gh : BkGh 𝔸} {D U : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q)} {σ' : Cfg 𝔸 S W Fml Y}
    {x' : LibSt 𝔸 S W Fml Y Q} {ρ : FinPerm 𝔸} {gL gE g₀ gx : Part 𝔸 W Fml}
    (hTbl : BackTbl ρ gh.Pc σ x σ') (hLib : BackLib dz U gh.Pc D σ x.env gE x')
    (hInv : BackInv sem own G gh D σ x gL gE) (hout : σ.out = FMap.empty)
    (hlk : ∀ ℓ, (ρ • x.pool).lk.val ℓ = (x.pool.lk.val ℓ).map (ρ • ·))
    (hth : ∀ a, (ρ • x.pool).th.val a = (x.pool.th.val a).map (ρ • ·))
    {T : Finset (RIx 𝔸)} {Fr : RIx 𝔸 → W}
    (mem_lib : ∀ k, k ≠ .rest → k ∈ x'.pool.slots → RIx.lib k ∈ T)
    (mem_tgt : ∀ k, k ≠ .env → k ≠ .rest → k ∈ σ'.slots → RIx.tgt k ∈ T)
    (mem_srest : RIx.srest ∈ T)
    (hFtgt : ∀ i, Fr (.tgt i) = (σ'.part gx i).1) (hFlib : ∀ i, Fr (.lib i) = (x'.pool.part gE i).1)
    (hFs : Fr .srest = σ.rest.1)
    (rl : 𝔸 → Prop) [DecidablePred rl]
    (hrl : ∀ ℓ, rl ℓ ↔ ∃ e0, x.pool.lk.val ℓ = some e0 ∧ (ℓ ∈ x.priv ∨ e0.2.isHeld = false))
    (k : Slot 𝔸) (hkenv : k ≠ .env) (hk : k ∈ σ.slots) :
    (σ.part g₀ k).1 = emp ∨ (toR gh.Pc x.priv σ.th.dom (.src k) ∈ T ∧
      toL gh.Pc x.priv x.env.pool.pool.dom x.pool.th.dom σ.th.dom rl
        (toR gh.Pc x.priv σ.th.dom (.src k)) = .src k ∧
      Fr (toR gh.Pc x.priv σ.th.dom (.src k)) = (σ.part g₀ k).1) := by
  cases k with
  | thr t =>
    obtain ⟨⟨c, p⟩, hcp⟩ := Option.ne_none_iff_exists'.1
      ((σ.pool.hdom t).1 (Cfg.thr_mem_slots.1 hk))
    have hto : t ∉ x.env.pool.pool.dom := fun h =>
      Finset.disjoint_left.1 hInv.libThr h (FMap.mem_dom_of_eq_some hcp)
    have hx' : x'.pool.pool.val t = some (Tree.bind c dz, p) := by
      rw [hLib.pool, FMap.val_eq_none hto, hcp]; rfl
    right
    refine ⟨mem_lib _ (by simp) (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some hx')), ?_, ?_⟩
    · delta toR toL; simp [hto]
    · delta toR; simp only [hFlib, Cfg.part, hx', hcp, Option.map_some,
        Option.getD_some]
  | tok t => exact Or.inl (Cfg.part_tok_fst σ g₀ t)
  | lock ℓ =>
    have hℓ := Cfg.lock_mem_slots.1 hk
    obtain ⟨⟨Rf, el⟩, hel⟩ := Option.ne_none_iff_exists'.1 ((σ.lk.hdom ℓ).1 hℓ)
    by_cases hPc : ℓ ∈ gh.Pc
    · right
      have hx' : x'.pool.lk.val ℓ = some (Rf, el) := by rw [hLib.lk, ite_eq_left hPc, hel]
      refine ⟨?_, ?_, ?_⟩
      · delta toR; simp only [ite_eq_left hPc]
        exact mem_lib _ (by simp) (Cfg.lock_mem_slots.2 (FMap.mem_dom_of_eq_some hx'))
      · delta toR toL; simp [hPc]
      · delta toR; simp only [ite_eq_left hPc, hFlib, Cfg.part, hx', hel]
    · have hTl := hTbl.lk ℓ
      rw [hlk] at hTl
      cases hRl : x.pool.lk.val ℓ with
      | none =>
        rw [hRl] at hTl
        by_cases hpk : ℓ ∈ x.park.2.2.1.dom
        · left
          obtain ⟨-, R', hR'⟩ := hInv.deadLk ℓ hpk
          simp only [Cfg.part, hR']
          rfl
        · right
          simp only [Option.map_none, hPc, hpk, or_self, ite_false] at hTl
          have hrl' : ¬ rl ℓ := fun h => by
            obtain ⟨e0, he0, -⟩ := (hrl ℓ).1 h
            rw [hRl] at he0
            cases he0
          refine ⟨?_, ?_, ?_⟩
          · delta toR; simp only [ite_eq_right hPc]
            exact mem_tgt _ (by simp) (by simp)
              (Cfg.lock_mem_slots.2 (FMap.mem_dom_of_eq_some (hTl.trans hel)))
          · delta toR toL; simp [hPc, hrl']
          · delta toR; simp only [ite_eq_right hPc, hFtgt, Cfg.part, hTl]
      | some e0 =>
        have hpv : ℓ ∉ x.priv := fun h =>
          Finset.disjoint_left.1 hInv.privApart h (Finset.mem_union_left _ hℓ)
        obtain ⟨Rf0, el0⟩ := e0
        cases el0 with
        | free r =>
          left
          have := hInv.cpLk ℓ Rf0 r hRl hpv
          simp only [Cfg.part, this]
          rfl
        | held =>
          right
          rw [hRl] at hTl
          simp [hpv, LockE.isHeld] at hTl
          have hrl' : ¬ rl ℓ := fun h' => by
            obtain ⟨e0, he0, h⟩ := (hrl ℓ).1 h'
            rw [hRl] at he0
            cases he0
            simp [hpv, LockE.isHeld] at h
          refine ⟨?_, ?_, ?_⟩
          · delta toR; simp only [ite_eq_right hPc]
            exact mem_tgt _ (by simp) (by simp)
              (Cfg.lock_mem_slots.2 (FMap.mem_dom_of_eq_some (hTl.trans hel)))
          · delta toR toL; simp [hPc, hrl']
          · delta toR; simp only [ite_eq_right hPc, hFtgt, Cfg.part, hTl]
  | ent a =>
    have ha := Cfg.ent_mem_slots.1 hk
    obtain ⟨⟨Qf, et⟩, het⟩ := Option.ne_none_iff_exists'.1 ((σ.th.hdom a).1 ha)
    by_cases hPc : a ∈ gh.Pc
    · right
      have hx' : x'.pool.th.val a = some (Qf, et) := by rw [hLib.th, ite_eq_left hPc, het]
      refine ⟨?_, ?_, ?_⟩
      · delta toR; simp only [ite_eq_left hPc]
        exact mem_lib _ (by simp) (Cfg.ent_mem_slots.2 (FMap.mem_dom_of_eq_some hx'))
      · delta toR toL; simp [hPc]
      · delta toR; simp only [ite_eq_left hPc, hFlib, Cfg.part, hx', het]
    · have hpv : a ∉ x.priv := fun h =>
        Finset.disjoint_left.1 hInv.privApart h (Finset.mem_union_right _ ha)
      by_cases hRa : a ∈ x.pool.th.dom
      · left
        obtain ⟨-, -, Q, p, -, hσa⟩ := hInv.cpTh a hRa hpv
        rcases hσa with h | h
        · rw [h] at het; cases het
        · simp only [Cfg.part, h]
          rfl
      · by_cases hpk : a ∈ x.park.2.1.dom
        · left
          obtain ⟨-, Q, hQ⟩ := hInv.deadTh a hpk
          simp only [Cfg.part, hQ]
          rfl
        · right
          have hRa' : a ∉ (ρ • x.pool).th.dom := fun h => hRa (by
            rw [FMap.hdom] at h ⊢
            rw [hth] at h
            exact fun h' => h (by rw [h']; rfl))
          have hTa : σ'.th.val a = σ.th.val a := by
            rw [hTbl.th, ite_eq_right hRa', ite_eq_right (by tauto)]
          refine ⟨?_, ?_, ?_⟩
          · delta toR; simp only [ite_eq_right hPc]
            exact mem_tgt _ (by simp) (by simp)
              (Cfg.ent_mem_slots.2 (FMap.mem_dom_of_eq_some (hTa.trans het)))
          · delta toR toL; simp [hPc, hRa]
          · delta toR; simp only [ite_eq_right hPc, hFtgt, Cfg.part, hTa]
  | out t =>
    exfalso
    have := Cfg.out_mem_slots.1 hk
    rw [hout] at this
    exact Finset.notMem_empty t this
  | rest =>
    exact Or.inr ⟨mem_srest, rfl, hFs⟩
  | env => exact absurd rfl hkenv

theorem proof_heap_old {Q : Type u} [MulAction (FinPerm 𝔸) Q] {gh : BkGh 𝔸} {D U : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q)}
    {x' : LibSt 𝔸 S W Fml Y Q} {gL gE : Part 𝔸 W Fml}
    (hLib : BackLib dz U gh.Pc D σ x.env gE x')
    (hInv : BackInv sem own G gh D σ x gL gE)
    {T : Finset (RIx 𝔸)} {Fr : RIx 𝔸 → W}
    (mem_lib : ∀ k, k ≠ .rest → k ∈ x'.pool.slots → RIx.lib k ∈ T)
    (mem_orest : RIx.orest ∈ T)
    (hFlib : ∀ i, Fr (.lib i) = (x'.pool.part gE i).1) (hFo : Fr .orest = x.env.pool.rest.1)
    (rl : 𝔸 → Prop) [DecidablePred rl]
    (k : Slot 𝔸) (hk : k ∈ x.env.pool.slots) :
    (x.env.pool.part gE k).1 = emp ∨ (toR gh.Pc x.priv σ.th.dom (.old k) ∈ T ∧
      toL gh.Pc x.priv x.env.pool.pool.dom x.pool.th.dom σ.th.dom rl
        (toR gh.Pc x.priv σ.th.dom (.old k)) = .old k ∧
      Fr (toR gh.Pc x.priv σ.th.dom (.old k)) = (x.env.pool.part gE k).1) := by
  have hpc : ∀ n, n ∈ x.env.pool.lk.dom ∨ n ∈ x.env.pool.th.dom → n ∉ gh.Pc := fun n hn h =>
    Finset.disjoint_left.1 hInv.pcApart h (by simp only [Finset.mem_union]; tauto)
  cases k with
  | thr t =>
    have ht := Cfg.thr_mem_slots.1 hk
    obtain ⟨cp, hcp⟩ := Option.ne_none_iff_exists'.1 ((x.env.pool.pool.hdom t).1 ht)
    have hx' : x'.pool.pool.val t = some cp := by rw [hLib.pool, hcp]; rfl
    right
    refine ⟨mem_lib _ (by simp) (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some hx')), ?_, ?_⟩
    · delta toR toL; simp [ht]
    · delta toR; simp only [hFlib, Cfg.part, hx', hcp]
  | tok t => exact Or.inl (Cfg.part_tok_fst _ _ t)
  | lock ℓ =>
    have hℓ := Cfg.lock_mem_slots.1 hk
    have hPc := hpc ℓ (Or.inl hℓ)
    have hx' : x'.pool.lk.val ℓ = x.env.pool.lk.val ℓ := by rw [hLib.lk, ite_eq_right hPc]
    right
    refine ⟨mem_lib _ (by simp) (Cfg.lock_mem_slots.2 ((x'.pool.lk.hdom ℓ).2
      (hx' ▸ (x.env.pool.lk.hdom ℓ).1 hℓ))), ?_, ?_⟩
    · delta toR toL; simp [hPc]
    · delta toR; simp only [hFlib, Cfg.part, hx']
  | ent a =>
    have ha := Cfg.ent_mem_slots.1 hk
    have hPc := hpc a (Or.inr ha)
    have hx' : x'.pool.th.val a = x.env.pool.th.val a := by rw [hLib.th, ite_eq_right hPc]
    right
    refine ⟨mem_lib _ (by simp) (Cfg.ent_mem_slots.2 ((x'.pool.th.hdom a).2
      (hx' ▸ (x.env.pool.th.hdom a).1 ha))), ?_, ?_⟩
    · delta toR toL; simp [hPc]
    · delta toR; simp only [hFlib, Cfg.part, hx']
  | out t =>
    right
    have ht : Slot.out t ∈ x'.pool.slots := by
      rw [Cfg.out_mem_slots, hLib.out]; exact Cfg.out_mem_slots.1 hk
    refine ⟨mem_lib _ (by simp) ht, rfl, ?_⟩
    delta toR; simp only [hFlib, Cfg.part, hLib.out]
  | rest => exact Or.inr ⟨mem_orest, rfl, hFo⟩
  | env =>
    refine Or.inr ⟨mem_lib .env (by intro h; cases h) Cfg.env_mem_slots, rfl, ?_⟩
    show Fr (.lib .env) = _
    rw [hFlib]
    rfl

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
theorem proof_heap_cover_lib {Q : Type u} [MulAction (FinPerm 𝔸) Q] {gh : BkGh 𝔸} {D U : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q)}
    {x' : LibSt 𝔸 S W Fml Y Q} {gE g₀ : Part 𝔸 W Fml}
    (hLib : BackLib dz U gh.Pc D σ x.env gE x')
    {Sl : Finset (LIx 𝔸)} {Fl : LIx 𝔸 → W}
    (mem_src : ∀ k, k ≠ .env → k ∈ σ.slots → LIx.src k ∈ Sl)
    (mem_old : ∀ k ∈ x.env.pool.slots, LIx.old k ∈ Sl)
    (hFsrc : ∀ i, Fl (.src i) = (σ.part g₀ i).1) (hFold : ∀ i, Fl (.old i) = (x.env.pool.part gE i).1)
    (rl : 𝔸 → Prop) [DecidablePred rl]
    (k : Slot 𝔸) (hkr : k ≠ .rest) (hk : k ∈ x'.pool.slots) :
    (x'.pool.part gE k).1 = emp ∨
      (toL gh.Pc x.priv x.env.pool.pool.dom x.pool.th.dom σ.th.dom rl (.lib k) ∈ Sl ∧
        toR gh.Pc x.priv σ.th.dom
          (toL gh.Pc x.priv x.env.pool.pool.dom x.pool.th.dom σ.th.dom rl (.lib k)) = .lib k ∧
        (x'.pool.part gE k).1 =
          Fl (toL gh.Pc x.priv x.env.pool.pool.dom x.pool.th.dom σ.th.dom rl (.lib k))) := by
  cases k with
  | thr t =>
    have ht := Cfg.thr_mem_slots.1 hk
    right
    by_cases hto : t ∈ x.env.pool.pool.dom
    · obtain ⟨cp, hcp⟩ := Option.ne_none_iff_exists'.1 ((x.env.pool.pool.hdom t).1 hto)
      have hx' : x'.pool.pool.val t = some cp := by rw [hLib.pool, hcp]; rfl
      refine ⟨?_, ?_, ?_⟩
      · delta toL; simp only [ite_eq_left hto]
        exact mem_old _ (Cfg.thr_mem_slots.2 hto)
      · delta toL toR; simp [hto]
      · delta toL; simp only [ite_eq_left hto, hFold, Cfg.part, hx', hcp]
    · have hx := hLib.pool t
      rw [FMap.val_eq_none hto] at hx
      obtain ⟨cp, hcp⟩ := Option.ne_none_iff_exists'.1 ((x'.pool.pool.hdom t).1 ht)
      rw [hcp] at hx
      obtain ⟨⟨c, p⟩, hσ⟩ : ∃ e, σ.pool.val t = some e := by
        cases h : σ.pool.val t with
        | none => rw [h] at hx; cases hx
        | some e => exact ⟨e, rfl⟩
      rw [hσ] at hx
      refine ⟨?_, ?_, ?_⟩
      · delta toL; simp only [ite_eq_right hto]
        exact mem_src _ (by simp) (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some hσ))
      · delta toL toR; simp [hto]
      · delta toL; simp only [ite_eq_right hto, hFsrc, Cfg.part, hcp, hσ]
        cases hx
        rfl
  | tok t => exact Or.inl (Cfg.part_tok_fst _ _ t)
  | lock ℓ =>
    have hℓ := Cfg.lock_mem_slots.1 hk
    right
    by_cases hPc : ℓ ∈ gh.Pc
    · have hx' : x'.pool.lk.val ℓ = σ.lk.val ℓ := by rw [hLib.lk, ite_eq_left hPc]
      refine ⟨?_, ?_, ?_⟩
      · delta toL; simp only [ite_eq_left hPc]
        exact mem_src _ (by simp) (Cfg.lock_mem_slots.2 ((σ.lk.hdom ℓ).2
          (hx' ▸ (x'.pool.lk.hdom ℓ).1 hℓ)))
      · delta toL toR; simp [hPc]
      · delta toL; simp only [ite_eq_left hPc, hFsrc, Cfg.part, hx']
    · have hx' : x'.pool.lk.val ℓ = x.env.pool.lk.val ℓ := by rw [hLib.lk, ite_eq_right hPc]
      refine ⟨?_, ?_, ?_⟩
      · delta toL; simp only [ite_eq_right hPc]
        exact mem_old _ (Cfg.lock_mem_slots.2 ((x.env.pool.lk.hdom ℓ).2
          (hx' ▸ (x'.pool.lk.hdom ℓ).1 hℓ)))
      · delta toL toR; simp [hPc]
      · delta toL; simp only [ite_eq_right hPc, hFold, Cfg.part, hx']
  | ent a =>
    have ha := Cfg.ent_mem_slots.1 hk
    right
    by_cases hPc : a ∈ gh.Pc
    · have hx' : x'.pool.th.val a = σ.th.val a := by rw [hLib.th, ite_eq_left hPc]
      refine ⟨?_, ?_, ?_⟩
      · delta toL; simp only [ite_eq_left hPc]
        exact mem_src _ (by simp) (Cfg.ent_mem_slots.2 ((σ.th.hdom a).2
          (hx' ▸ (x'.pool.th.hdom a).1 ha)))
      · delta toL toR; simp [hPc]
      · delta toL; simp only [ite_eq_left hPc, hFsrc, Cfg.part, hx']
    · have hx' : x'.pool.th.val a = x.env.pool.th.val a := by rw [hLib.th, ite_eq_right hPc]
      refine ⟨?_, ?_, ?_⟩
      · delta toL; simp only [ite_eq_right hPc]
        exact mem_old _ (Cfg.ent_mem_slots.2 ((x.env.pool.th.hdom a).2
          (hx' ▸ (x'.pool.th.hdom a).1 ha)))
      · delta toL toR; simp [hPc]
      · delta toL; simp only [ite_eq_right hPc, hFold, Cfg.part, hx']
  | out t =>
    right
    have ht : Slot.out t ∈ x.env.pool.slots := by
      rw [Cfg.out_mem_slots, ← hLib.out]; exact Cfg.out_mem_slots.1 hk
    refine ⟨mem_old _ ht, rfl, ?_⟩
    show _ = Fl (.old (.out t))
    simp only [hFold, Cfg.part, hLib.out]
  | rest => exact absurd rfl hkr
  | env =>
    refine Or.inr ⟨mem_old _ Cfg.env_mem_slots, rfl, ?_⟩
    show _ = Fl (.old .env)
    rw [hFold]
    rfl

theorem proof_back_heap_eq {gh : BkGh 𝔸} {D U : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {σ' : Cfg 𝔸 S W Fml Y}
    {x' : LibSt 𝔸 S W Fml Y E.Q} {pre : List (𝔸 × 𝔸)}
    (hP : Proph pre x) (hPool : BackPool (bdPerm pre) σ x σ')
    (hTbl : BackTbl (bdPerm pre) gh.Pc σ x σ')
    (hLib : BackLib dz U gh.Pc D σ x.env (E.part x.env.env) x')
    (hInv : BackInv sem own G gh D σ x ((Env.liberal M sem E F).part x.env)
      (E.part x.env.env))
    (hout : σ.out = FMap.empty) {g₀ cc z' : Part 𝔸 W Fml}
    (hcc : BigJoin (σ.part g₀) (σ.slots.erase .env) cc)
    (hz' : BigJoin (σ'.part ((Env.liberal M sem E F).part x')) σ'.slots z') :
    Join cc.1 (bdPerm pre • x.prod.1) z'.1 := by
  classical
  set ρ := bdPerm pre with hρ
  set gE := E.part x.env.env with hgE
  set gL : Part 𝔸 W Fml := stripTok x.env.priv x.env.prod with hgL
  have hgLe : (Env.liberal M sem E F).part x.env = gL := rfl
  have hgx : (Env.liberal M sem E F).part x' = stripTok x'.priv x'.prod := rfl
  rw [hgx] at hz'
  rw [hgLe] at hInv
  set gx : Part 𝔸 W Fml := stripTok x'.priv x'.prod with hgxd

  obtain ⟨s0, -, hs0, hs0seen, hs0w⟩ := hInv.libFix
  have hρgL : ρ • gL = gL := hP.fix_smul (lib_part_supports hs0) hs0seen hs0w
  have hTsupp := Tbl.supports_iff.1 (Cfg.supports_iff.1 hInv.seenPool).1
  have hfixL : ∀ ℓ ∈ x.pool.lk.dom, ρ ℓ = ℓ := fun ℓ hℓ =>
    hP.fix (FMap.dom_subset_of_supports hTsupp.1 hℓ)
      (Finset.disjoint_left.1 hInv.ownWait (Finset.mem_union_left _ hℓ))
  have hfixT : ∀ a ∈ x.pool.th.dom, ρ a = a := fun a ha =>
    hP.fix (FMap.dom_subset_of_supports hTsupp.2 ha)
      (Finset.disjoint_left.1 hInv.ownWait (Finset.mem_union_right _ ha))
  have hlk : ∀ ℓ, (ρ • x.pool).lk.val ℓ = (x.pool.lk.val ℓ).map (ρ • ·) :=
    FMap.smul_val_fix hfixL
  have hth : ∀ a, (ρ • x.pool).th.val a = (x.pool.th.val a).map (ρ • ·) :=
    FMap.smul_val_fix hfixT

  obtain ⟨r₀, ph, hr₀, hph, hrest'⟩ := hPool.rest
  set Fp := (x.pool.th.dom.filter fun a => a ∉ x.priv ∧ a ∉ σ.th.dom).image (fun a => ρ a)
    with hFp
  set Fr : RIx 𝔸 → W := RIx.fam (fun i => (σ'.part gx i).1) (fun i => (x'.pool.part gE i).1)
    (fun a => ((ρ • x.pool).part gL (.ent a)).1) (ρ • r₀).1 x.env.pool.rest.1 σ.rest.1 with hFr
  set tl := ({RIx.orest} ∪ {RIx.srest} : Finset (RIx 𝔸)) ∪ (x'.pool.slots.erase .rest).image RIx.lib
    with htl
  set tr := ({RIx.r0} ∪ Fp.image RIx.ph : Finset (RIx 𝔸)) ∪
    ((σ'.slots.erase .env).erase .rest).image RIx.tgt with htr
  have hR : BigJoin Fr (tl ∪ tr) z'.1 := by
    have hz1 := bigJoin_fst hz'
    obtain ⟨a1, ha1, hj1⟩ := hz1.take Cfg.env_mem_slots
    obtain ⟨a2, ha2, hj2⟩ := ha1.take
      (Finset.mem_erase.2 ⟨by simp, Cfg.rest_mem_slots⟩)
    have hx1 := bigJoin_fst hLib.prod
    obtain ⟨a3, ha3, hj3⟩ := hx1.take Cfg.rest_mem_slots
    have hph' := bigJoin_fst (hph.smul ρ (φ := fun a => ρ a) (MulAction.injective ρ)
      (f' := fun a => (ρ • x.pool).part gL (.ent a)) fun a => by
        have := Cfg.part_smul ρ x.pool gL (.ent a)
        rw [hρgL] at this
        exact this)
    have hTl : BigJoin Fr tl x'.prod.1 := by
      refine BigJoin.union ?_ (BigJoin.union ?_ (BigJoin.singleton Fr RIx.orest)
        (BigJoin.singleton Fr RIx.srest) hLib.rest.1)
        (ha3.image RIx.lib (fun _ _ _ _ h => RIx.lib.inj h) Fr fun _ _ => rfl) hj3
      · simp [Finset.disjoint_left]
      · simp
    have hTr : BigJoin Fr tr a1 := by
      refine BigJoin.union ?_ (BigJoin.union ?_ (BigJoin.singleton Fr RIx.r0)
        (hph'.image RIx.ph (fun _ _ _ _ h => RIx.ph.inj h) Fr fun _ _ => rfl) hrest'.1)
        (ha2.image RIx.tgt (fun _ _ _ _ h => RIx.tgt.inj h) Fr fun _ _ => rfl) hj2
      · simp [Finset.disjoint_left]
      · simp
    refine BigJoin.union ?_ hTl hTr hj1
    rw [Finset.disjoint_left]
    rintro _ h1 h2
    simp only [tl, tr, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at h1 h2
    rcases h1 with (rfl | rfl) | ⟨k, -, rfl⟩ <;>
      rcases h2 with (h | ⟨k', -, h⟩) | ⟨k', -, h⟩ <;> cases h

  set Fl : LIx 𝔸 → W := LIx.fam (fun i => (σ.part g₀ i).1) (fun i => (x.env.pool.part gE i).1)
    (fun i => ((ρ • x.pool).part gL i).1) with hFl
  set sl := (σ.slots.erase .env).image LIx.src with hsl
  set sr := x.env.pool.slots.image LIx.old ∪ ((ρ • x.pool).slots.erase .env).image LIx.rst
    with hsr
  obtain ⟨rl, hrl⟩ : ∃ rl : 𝔸 → Prop, ∀ ℓ, rl ℓ ↔ ∃ e0, x.pool.lk.val ℓ = some e0 ∧
    (ℓ ∈ x.priv ∨ e0.2.isHeld = false) := ⟨_, fun _ => Iff.rfl⟩
  have hr0 : (ρ • r₀).1 = ((ρ • x.pool).part gL .rest).1 := by
    show ρ • r₀.1 = ρ • x.pool.rest.1
    have := hr₀.1
    rw [hInv.parkHeap] at this
    rw [join_func this (join_emp _)]
  have mem_lib : ∀ k, k ≠ .rest → k ∈ x'.pool.slots → RIx.lib k ∈ tl ∪ tr := fun k h1 h2 => by
    simp only [tl, Finset.mem_union, Finset.mem_image, Finset.mem_erase]
    exact Or.inl (Or.inr ⟨k, ⟨h1, h2⟩, rfl⟩)
  have mem_tgt : ∀ k, k ≠ .env → k ≠ .rest → k ∈ σ'.slots → RIx.tgt k ∈ tl ∪ tr :=
    fun k h1 h2 h3 => by
    simp only [tr, Finset.mem_union, Finset.mem_image, Finset.mem_erase]
    exact Or.inr (Or.inr ⟨k, ⟨h2, h1, h3⟩, rfl⟩)
  have mem_ph : ∀ a ∈ Fp, RIx.ph a ∈ tl ∪ tr := fun a ha => by
    simp only [tr, Finset.mem_union, Finset.mem_image]
    exact Or.inr (Or.inl (Or.inr ⟨a, ha, rfl⟩))
  have mem_ph' : ∀ a ∈ x.pool.th.dom, a ∉ x.priv → a ∉ σ.th.dom → RIx.ph a ∈ tl ∪ tr :=
    fun a ha h1 h2 => mem_ph a (by
      rw [hFp, Finset.mem_image]
      exact ⟨a, Finset.mem_filter.2 ⟨ha, h1, h2⟩, hfixT a ha⟩)
  have mem_r0 : RIx.r0 ∈ tl ∪ tr := by simp only [tr, Finset.mem_union, Finset.mem_singleton]; tauto
  have mem_orest : RIx.orest ∈ tl ∪ tr := by
    simp only [tl, Finset.mem_union, Finset.mem_singleton]; tauto
  have mem_srest : RIx.srest ∈ tl ∪ tr := by
    simp only [tl, Finset.mem_union, Finset.mem_singleton]; tauto
  have mem_src : ∀ k, k ≠ .env → k ∈ σ.slots → LIx.src k ∈ sl ∪ sr := fun k h1 h2 => by
    simp only [sl, Finset.mem_union, Finset.mem_image, Finset.mem_erase]
    exact Or.inl ⟨k, ⟨h1, h2⟩, rfl⟩
  have mem_old : ∀ k ∈ x.env.pool.slots, LIx.old k ∈ sl ∪ sr := fun k h1 => by
    simp only [sr, Finset.mem_union, Finset.mem_image]
    exact Or.inr (Or.inl ⟨k, h1, rfl⟩)
  have mem_rst : ∀ k, k ≠ .env → k ∈ (ρ • x.pool).slots → LIx.rst k ∈ sl ∪ sr := fun k h1 h2 => by
    simp only [sr, Finset.mem_union, Finset.mem_image, Finset.mem_erase]
    exact Or.inr (Or.inr ⟨k, ⟨h1, h2⟩, rfl⟩)
  have h1 : ∀ i ∈ sl ∪ sr, Fl i = emp ∨
      (toR gh.Pc x.priv σ.th.dom i ∈ tl ∪ tr ∧
        toL gh.Pc x.priv x.env.pool.pool.dom x.pool.th.dom σ.th.dom rl
          (toR gh.Pc x.priv σ.th.dom i) = i ∧
        Fr (toR gh.Pc x.priv σ.th.dom i) = Fl i) := by
    intro i hi
    simp only [sl, sr, Finset.mem_union, Finset.mem_image, Finset.mem_erase] at hi
    rcases hi with ⟨k, ⟨hkenv, hk⟩, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨k, ⟨hkenv, hk⟩, rfl⟩
    · exact proof_heap_src hTbl hLib hInv hout hlk hth mem_lib mem_tgt mem_srest (fun _ => rfl)
        (fun _ => rfl) rfl rl hrl k hkenv hk
    · exact proof_heap_old hLib hInv mem_lib mem_orest (fun _ => rfl) rfl rl k hk
    · exact heap_rst hPool hTbl hlk hth mem_tgt mem_ph' mem_r0 (fun _ => rfl) (fun _ => rfl) hr0
        rl hrl k hkenv hk
  have h3 : ∀ j ∈ tl ∪ tr, Fr j = emp ∨
      (toL gh.Pc x.priv x.env.pool.pool.dom x.pool.th.dom σ.th.dom rl j ∈ sl ∪ sr ∧
        toR gh.Pc x.priv σ.th.dom
          (toL gh.Pc x.priv x.env.pool.pool.dom x.pool.th.dom σ.th.dom rl j) = j ∧
        Fr j = Fl (toL gh.Pc x.priv x.env.pool.pool.dom x.pool.th.dom σ.th.dom rl j)) := by
    intro j hj
    simp only [tl, tr, Finset.mem_union, Finset.mem_image, Finset.mem_erase,
      Finset.mem_singleton] at hj
    rcases hj with ((rfl | rfl) | ⟨k, ⟨hkr, hk⟩, rfl⟩) | ((rfl | ⟨a, ha, rfl⟩) | ⟨k, ⟨hkr, hke, hk⟩, rfl⟩)
    · exact Or.inr ⟨mem_old _ Cfg.rest_mem_slots, rfl, rfl⟩
    · exact Or.inr ⟨mem_src _ (by simp) Cfg.rest_mem_slots, rfl, rfl⟩
    · exact proof_heap_cover_lib hLib mem_src mem_old (fun _ => rfl) (fun _ => rfl) rl k hkr hk
    · exact Or.inr ⟨mem_rst _ (by simp) Cfg.rest_mem_slots, rfl, hr0⟩
    · rw [hFp, Finset.mem_image] at ha
      obtain ⟨b, hb, rfl⟩ := ha
      obtain ⟨hbR, hbp, hbs⟩ := Finset.mem_filter.1 hb
      rw [hfixT b hbR]
      have hbd : b ∈ (ρ • x.pool).th.dom := by
        rw [FMap.hdom, hth]
        obtain ⟨e0, he0⟩ := Option.ne_none_iff_exists'.1 ((x.pool.th.hdom b).1 hbR)
        rw [he0]
        exact Option.some_ne_none _
      have hc : ¬ (b ∈ x.priv ∨ b ∈ σ.th.dom) := by tauto
      refine Or.inr ⟨mem_rst _ (by simp) (Cfg.ent_mem_slots.2 hbd), ?_, rfl⟩
      delta toL toR; simp [hc]
    · exact heap_cover_tgt hPool hTbl hInv hlk hth mem_src mem_rst (fun _ => rfl) (fun _ => rfl)
        rl hrl k hke hkr hk
  have hL : BigJoin Fl (sl ∪ sr) z'.1 := BigJoin.transfer
    (toR gh.Pc x.priv σ.th.dom)
    (toL gh.Pc x.priv x.env.pool.pool.dom x.pool.th.dom σ.th.dom rl) h1 h3 hR
  obtain ⟨c1, c2, hc1, hc2, hc⟩ := hL.split (by
    rw [Finset.disjoint_left]
    rintro _ h1 h2
    simp only [sl, sr, Finset.mem_union, Finset.mem_image] at h1 h2
    obtain ⟨k, -, rfl⟩ := h1
    rcases h2 with ⟨k', -, h⟩ | ⟨k', -, h⟩ <;> cases h)
  have e1 : c1 = cc.1 := hc1.func ((bigJoin_fst hcc).image LIx.src
    (fun _ _ _ _ h => LIx.src.inj h) Fl fun _ _ => rfl)
  have e2 : c2 = ρ • x.prod.1 := by
    have hpr := Cfg.prod_smul ρ hInv.prodOk
    rw [hρgL, ← Cfg.slots_smul] at hpr
    obtain ⟨b4, hb4, hj4⟩ := (bigJoin_fst hpr).take Cfg.env_mem_slots
    refine hc2.func (BigJoin.union ?_ ((bigJoin_fst hInv.libProd).image LIx.old
      (fun _ _ _ _ h => LIx.old.inj h) Fl fun _ _ => rfl)
      (hb4.image LIx.rst (fun _ _ _ _ h => LIx.rst.inj h) Fl fun _ _ => rfl) hj4)
    simp [Finset.disjoint_left]
  rw [e1, e2] at hc
  exact hc

end

end SSA.V76b54c82.SC.Pool
