module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdFlush.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdThrAcq.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdThrAcqC
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt markHeld stripTok)
open _root_.SSA.V13afee2b.SC.Pool (fta_cell_fml fta_tkn_of_strip)
open _root_.SSA.V2a3fbcd1.SC.Pool (BackPool LzSt OwnKind bdPerm lib_part_supports tkn)
open _root_.SSA.V35c1ddb8.SC.Pool (BackTbl Proph)
open _root_.SSA.V6807f849.SC.Pool (CellFree FMap.smul_val_fixed FMap.without_insert sub_of_slot)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn RoundPool)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)
open _root_.SSA.Vf0941925.SC.Pool (ftf_backTbl_update_at)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_fta2_prodAt_acq {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    {X : Type u} {σ : Cfg 𝔸 S W Fml X} {g z p p' : Part 𝔸 W Fml} {ℓ : 𝔸}
    {r : Part 𝔸 W Fml} {T' : Tbl 𝔸 W Fml} {i : Slot 𝔸}
    (h : TAct sem σ.toTbl p (.acquire ℓ r) T' p')
    (hz : BigJoin (σ.part g) σ.slots z) (hi : i ∈ σ.slots)
    (hil : ∀ ℓ, i ≠ .lock ℓ) (hp : σ.part g i = p)
    (hacq : ∀ cz, z.2.2.1.val ℓ = some cz → cz.held = false) :
    ∃ cz, z.2.2.1.val ℓ = some cz ∧
      BigJoin (Function.update ((σ.withTbl T').part g) i p') (σ.withTbl T').slots
        ((z.1, z.2.1, z.2.2.1.insert ℓ (cz.setHeld true), z.2.2.2) : Part 𝔸 W Fml) := by
  obtain ⟨E, hE, hpE⟩ := hz.take hi
  rw [hp] at hpE
  have hpz : Sub p z := Sub.of_join_left hpE
  cases h with
  | acquire _ cl _ hh hj hl hj₁ hj' =>
    have hjs : Slot.lock ℓ ∈ σ.slots := Cfg.lock_mem_slots.2 (FMap.mem_dom_of_eq_some hl)
    obtain ⟨e, he, hje⟩ := hE.take (Finset.mem_erase.2 ⟨(hil ℓ).symm, hjs⟩)
    rw [Cfg.part_lock_of hl] at hje
    obtain ⟨cz, hcz, -⟩ := cell_sub (Sub.trans (Sub.of_join_right hj) hpz)
    have hs : cl.held = cz.held := by rw [hh, hacq cz hcz]
    obtain ⟨x, hx, hxc⟩ := join_xchg hj hpE
    obtain ⟨y, hy, hyE⟩ := join_xchg hx (cell_flip_part hxc hcz hs true)
    obtain rfl := join_func hj₁ hy
    obtain ⟨u, hu, hue⟩ := join_assoc' hyE hje
    obtain rfl := join_func hj' hu
    refine ⟨cz, hcz, ?_⟩
    rw [Cfg.part_lkIns, Cfg.slots_lkIns, Finset.insert_eq_of_mem hjs]
    exact BigJoin.keep2 hi hjs (hil ℓ) he (join_comm (join_emp e)) hue

theorem proof_fta2_shown_copy {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
    {Q₀ : Type u} {x x' : LzSt 𝔸 S W Fml Y Q₀} {n : 𝔸} {R R' : Fml}
    {r' : Part 𝔸 W Fml} {cz : LCell Fml}
    (hlk : x'.pool.lk = x.pool.lk.insert n (R, .held)) (hpriv : x'.priv = x.priv)
    (hn : n ∉ x.priv) (hfree : x.pool.lk.val n = some (R', .free r'))
    (hcz : x.prod.2.2.1.val n = some cz)
    (hprod : x'.prod = (x.prod.1, x.prod.2.1, x.prod.2.2.1.insert n (cz.setHeld true),
      x.prod.2.2.2)) :
    (shown x') = (shown x) := by
  rw [shown, shown, hprod, hpriv, hlk]
  simp only [markHeld, stripTok]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
  refine FMap.ext_val (funext fun m => ?_)
  simp only [FMap.mapOn, FMap.without]
  by_cases hm : m = n
  · subst hm
    have h1 : m ∉ ((Insert.insert m x.pool.lk.dom \ x.priv).filter fun ℓ =>
        ((x.pool.lk.insert m (R, LockE.held)).val ℓ).map (fun e => e.2.isHeld) = some false) := by
      rw [Finset.mem_filter, FMap.val_insert_self]
      rintro ⟨-, h⟩
      cases h
    have h2 : m ∈ ((x.pool.lk.dom \ x.priv).filter fun ℓ =>
        (x.pool.lk.val ℓ).map (fun e => e.2.isHeld) = some false) := by
      rw [Finset.mem_filter, Finset.mem_sdiff, hfree]
      exact ⟨⟨FMap.mem_dom_of_eq_some hfree, hn⟩, rfl⟩
    rw [FMap.dom_insert, ite_eq_right h1, ite_eq_left h2, ite_eq_right hn, ite_eq_right hn, FMap.val_insert_self, hcz]
    rfl
  · have h1 : m ∈ ((Insert.insert n x.pool.lk.dom \ x.priv).filter fun ℓ =>
        ((x.pool.lk.insert n (R, LockE.held)).val ℓ).map (fun e => e.2.isHeld) = some false) ↔
        m ∈ ((x.pool.lk.dom \ x.priv).filter fun ℓ =>
        (x.pool.lk.val ℓ).map (fun e => e.2.isHeld) = some false) := by
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_sdiff,
        Finset.mem_insert, FMap.val_insert_of_ne _ hm]
      simp only [hm, false_or]
    rw [FMap.dom_insert]
    simp only [h1, FMap.val_insert_of_ne _ hm]

theorem proof_ftaCopyOk (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FtaCopyOk M sem E own G Rs F τz d Jr := by
  intro H θ pre gh x D σr σr' q q' B N ℓ r l₀ z l acc hC hat hfit hl hb hacc hMv hF hB htk _hst hJ
    ho hkp ho'
  refine fwdMoveTo_of_W (fwdFlushOk E own G Rs F τz d Jr) H ?_
  cases hl
  obtain ⟨ρ, ga, o⟩ := q
  obtain ⟨ρ', ga', o'⟩ := q'
  have hb0 := hb
  cases hb0 with
  | mk hbs hbj =>
  cases hbs with
  | node hs hn hT =>
  cases hn with
  | acquire =>
  cases hT with
  | acquire _ cl _ hh hj hlT hj₁ hj' =>
  cases hMv with
  | node hE hnew =>
  cases hE with
  | node hpl hT' =>
  cases hT' with
  | acquire _ cl' _ hh' hjR hlR hj₁R hjrR =>
  rename_i s p pa T₀ κ p₀ p₁ p₀R p₁R
  have hW := H.back.w1
  have hsem := H.back.semEq
  obtain ⟨Dl, σl, ql⟩ := l
  have hql : ql = Sum.inl x := hat.st
  subst hql
  obtain ⟨zl, hFl⟩ := hat.fitL
  have hpool : ρ.pool ≠ FMap.empty := fun h => by
    have hm := FMap.mem_dom_of_eq_some hs
    rw [h] at hm
    simp [FMap.empty] at hm
  have hph := hat.phase
  rcases hph with ⟨hp0, -⟩ | ⟨-, hσo, hI⟩
  · exact absurd hp0 hpool
  set gL := (Env.liberal M sem E F).part x.env with hgL
  set bd : FinPerm 𝔸 := bdPerm pre with hbd
  set μ : FinPerm 𝔸 := bd⁻¹ * θ with hμ
  have hbdμ : bd * μ = θ := by rw [hμ, mul_inv_cancel_left]
  obtain ⟨hnp, R₀, r₀, he⟩ := hC
  set n : 𝔸 := θ ℓ with hn
  have hnl : n ∈ x.pool.lk.dom := FMap.mem_dom_of_eq_some he
  have hbdn : bd n = n := fta_fix_own hat.toFwdAtW hpool (Finset.mem_union_left _ hnl)
  have hμℓ : (μ • ℓ : 𝔸) = n := by
    show μ ℓ = n
    rw [hμ, FinPerm.mul_apply, FinPerm.inv_apply_of_fixes hbdn]

  have hpl' : bd • x.pool.pool = θ • ρ.pool := hat.rest.pool.symm
  have hxpool : x.pool.pool = μ • ρ.pool := by rw [hμ, mul_smul, ← hpl', inv_smul_smul]
  have htx : x.pool.pool.val (μ s) = some (Tree.node ⟨Sum.inr ThrKind.acquire, μ • ℓ⟩
      (fun r => μ • κ (μ⁻¹ • r)), μ • p) := by
    rw [hxpool]; exact Cfg.pool_smul_node μ hs

  have hρp : Sub p ga := by
    have h := sub_of_slot hat.prodR (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some hs))
    rwa [Cfg.part_thr_of hs] at h
  have hfml : cl.fml = cl'.fml := fta_cell_fml hj hρp hjR

  have hθlk : (θ • σr).lk.val n = some (θ • (cl'.fml, LockE.free r)) := FMap.smul_val_of_some θ hlR
  have hbde : (bd • x.pool).lk.val n = some (bd • (R₀, LockE.free r₀)) := by
    show (bd • x.pool.lk).val n = _
    rw [FMap.smul_val_fixed hbdn, he]; rfl
  have heθ : bd • (R₀, LockE.free r₀) = θ • (cl'.fml, LockE.free r) := by
    have h := hat.tbl.lk n
    rw [hbde] at h
    have h' : (θ • σr).lk.val n = some (bd • (R₀, LockE.free r₀)) :=
      h.trans (ite_eq_left (Or.inr rfl))
    rw [hθlk] at h'
    exact (Option.some.inj h').symm
  have he' : ((R₀, LockE.free r₀) : Fml × LockE (Part 𝔸 W Fml)) = μ • (cl'.fml, LockE.free r) := by
    rw [hμ, mul_smul, ← heθ, inv_smul_smul]
  have hR₀ : R₀ = (μ • cl).fml := by
    have := congrArg Prod.fst he'
    rw [LCell.smul_fml, hfml]; exact this
  have hxlk : x.pool.lk.val (μ • ℓ) = some ((μ • cl).fml, .free (μ • r)) := by
    rw [hμℓ, he, he', LCell.smul_fml, hfml]; rfl

  have hσln : σl.lk.val n = some (R₀, .held) := hI.cpLk n R₀ r₀ he hnp
  have hbdR : bd • R₀ = R₀ := by
    obtain ⟨sc, hsc, hscw⟩ := hI.conf
    obtain ⟨-, hRsc, -⟩ := Tbl.supports_lk (Cfg.supports_tbl hsc) hσln
    obtain ⟨-, hRseen, -⟩ := Tbl.supports_lk (Cfg.supports_tbl hI.seenPool) he
    exact hat.proph.fix_smul (supp_supports (𝔸 := 𝔸) R₀) hRseen
      (Finset.disjoint_of_subset_left hRsc (Finset.disjoint_union_right.1 hscw).1)
  have hθfml : θ • cl'.fml = R₀ := by
    have := congrArg Prod.fst heθ
    exact this.symm.trans hbdR

  have hjl : Join (μ • p₀) (cell W (μ • ℓ) (μ • cl)) (μ • p) := by
    have h := NomSepAlg.join_smul μ hj; rw [smul_cell] at h; exact h
  have hj₁l : Join (μ • p₀) (cell W (μ • ℓ) ((μ • cl).setHeld true)) (μ • p₁) := by
    have h := NomSepAlg.join_smul μ hj₁; rw [smul_cell] at h; exact h
  have hj'l : Join (μ • p₁) (μ • r) (μ • pa) := NomSepAlg.join_smul μ hj'
  have hTA : TAct sem x.pool.toTbl (μ • p) (.acquire (μ • ℓ) (μ • r))
      (x.pool.toTbl.lkIns (μ • ℓ) ((μ • cl).fml, .held)) (μ • pa) :=
    TAct.acquire (μ • ℓ) (μ • cl) (μ • r) hh hjl hxlk hj₁l hj'l
  have hstl : Step M sem (x.pool.withTbl x.pool.toTbl) gL (μ s) ∅ (supp (μ • r))
      ((x.pool.withTbl (x.pool.toTbl.lkIns (μ • ℓ) ((μ • cl).fml, .held))).setThr (μ s)
        ((fun r => μ • κ (μ⁻¹ • r)) PUnit.unit) (μ • pa)) :=
    Step.acquire htx hTA

  have hpk : n ∉ x.park.2.2.1.dom := fun h => (hI.deadLk n h).1 hnl
  have hcf : CellFree n x.prod :=
    fta_cellFree_prod hsem hat.toFwdAtW hpool hfit hlR hbdn hpk
  have hts : Slot.thr (μ s) ∈ x.pool.slots :=
    Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some htx)
  obtain ⟨cz, hcz, hprod0⟩ := proof_fta2_prodAt_acq (σ := x.pool) (g := gL) hTA hI.prodOk hts
    (fun _ h => by cases h) (Cfg.part_thr_of htx)
    (fun cz hcz => by rw [hμℓ] at hcz; exact hcf cz hcz)
  set g₁' : Part 𝔸 W Fml :=
    (x.prod.1, x.prod.2.1, x.prod.2.2.1.insert (μ • ℓ) (cz.setHeld true), x.prod.2.2.2) with hg₁'
  have hstrip : stripTok {μ • ℓ} g₁' = stripTok {μ • ℓ} x.prod := by
    simp only [hg₁', stripTok]
    rw [FMap.without_insert _ (Finset.mem_singleton_self _)]
  set σ₂' : Cfg 𝔸 S W Fml Y :=
    (x.pool.withTbl (x.pool.toTbl.lkIns (μ • ℓ) ((μ • cl).fml, .held))).setThr (μ s)
      ((fun r => μ • κ (μ⁻¹ • r)) PUnit.unit) (μ • pa) with hσ₂'
  have hprod : BigJoin ((σ₂'.setRest σ₂'.rest).part gL) (σ₂'.setRest σ₂'.rest).slots g₁' := by
    show BigJoin (σ₂'.part gL) σ₂'.slots g₁'
    have hts' : Slot.thr (μ s) ∈
        (x.pool.withTbl (x.pool.toTbl.lkIns (μ • ℓ) ((μ • cl).fml, .held))).slots :=
      Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some htx)
    rw [hσ₂', Cfg.part_setThr, Cfg.slots_setThr, Finset.insert_eq_of_mem hts']
    exact hprod0
  set x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q) :=
    ⟨σ₂'.setRest σ₂'.rest, g₁', x.env, x.wait, x.priv, x.bound, x.seen, x.park⟩ with hx'
  have hx'eq : x' = ⟨σ₂'.setRest σ₂'.rest, g₁', x.env, x.wait, x.priv ∪ ∅, x.bound, x.seen ∪ ∅,
      x.park⟩ := by
    rw [Finset.union_empty, Finset.union_empty]
  have hx'lk : ∀ m, m ≠ μ • ℓ → x'.pool.lk.val m = x.pool.lk.val m := fun m hm =>
    FMap.val_insert_of_ne _ hm _
  have hsh : (shown x') = (shown x) := by
    exact proof_fta2_shown_copy (n := μ • ℓ) (R := (μ • cl).fml) rfl rfl (hμℓ ▸ hnp) (hμℓ ▸ he) hcz rfl
  have hna : ∀ (k : S.Kind) (v : S.Arg k)
      (κ' : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R Y) (p' : Part 𝔸 W Fml),
      x.pool.pool.val (μ s) ≠ some (Tree.node ⟨.inl k, v⟩ κ', p') := fun k v κ' p' h => by
    rw [htx] at h
    have := congrArg ActSig.Act.kind (Tree.node_act_inj (Prod.mk.inj (Option.some.inj h)).1)
    cases this

  have hbs : BStep M sem ρ s ∅ (supp r) (.node (.acquire ℓ r)) (ρ.setThr s (κ PUnit.unit) pa) :=
    BStep.node hs NodeOf.acquire (TAct.acquire (T := T₀) ℓ cl r hh hj hlT hj₁ hj')
  have hMv0 : Move sem σr ga (.node (.acquire ℓ r))
      (σr.withTbl (σr.toTbl.lkIns ℓ (cl'.fml, .held))) ga' :=
    Move.node (EAct.node hpl (TAct.acquire ℓ cl' r hh' hjR hlR hj₁R hjrR)) hnew
  have hrm : (Env.goOn M sem E F d).move (ρ, ga, o) ∅ (supp r) (.node (.acquire ℓ r)) acc
      (ρ.setThr s (κ PUnit.unit) pa, ga', o) :=
    Or.inl ⟨RsThr.thr (LRel.node _) hb, hacc⟩

  obtain ⟨s₀, hs₀D, hs₀σ, hs₀q, hs₀θ⟩ := hat.names
  have hs₀ρ : Supports (↑s₀ : Set 𝔸) ρ := fun π hπ =>
    congrArg (fun q : (Env.goOn M sem E F d).Q => q.1) (hs₀q π hπ)
  have hs₀o : Supports (↑s₀ : Set 𝔸) o := fun π hπ =>
    congrArg (fun q : (Env.goOn M sem E F d).Q => q.2.2) (hs₀q π hπ)
  obtain ⟨hℓs₀, hRs₀, hes₀⟩ := Tbl.supports_lk (Cfg.supports_tbl hs₀σ) hlR
  have hrs₀ : Supports (↑s₀ : Set 𝔸) r := fun π hπ => by
    have h := hes₀ π hπ
    rw [LockE.smul_free] at h
    exact LockE.free.inj h
  have hsr : supp r ⊆ s₀ := supp_subset hrs₀
  obtain ⟨hρ's, -⟩ := BStep.supports hW H.back.pers H.back.noInv hbs hs₀ρ
  have hgiv : (MvLbl.node (Lbl.acquire ℓ r) : MvLbl 𝔸 W Fml Y).given = supp r := rfl
  rw [hgiv, Finset.union_empty, Finset.union_eq_left.2 hsr] at hρ's
  have hσ's : Supports (↑s₀ : Set 𝔸) (σr.withTbl (σr.toTbl.lkIns ℓ (cl'.fml, .held))) :=
    Cfg.supports_withTbl hs₀σ (Tbl.supports_lkIns (Cfg.supports_tbl hs₀σ) hℓs₀
      (fun π hπ => by
        show (π • cl'.fml, π • LockE.held) = (cl'.fml, LockE.held)
        rw [((supp_supports (𝔸 := 𝔸) cl'.fml).mono (Finset.coe_subset.2 hRs₀)) π hπ]; rfl))
  have hgas : Supports (↑s₀ : Set 𝔸) ga' := Cfg.supports_prod hρ's (lib_part_supports hs₀o) hbj
  have hq's : Supports (↑s₀ : Set 𝔸)
      ((ρ.setThr s (κ PUnit.unit) pa, ga', o) : (Env.goOn M sem E F d).Q) := fun π hπ =>
    Prod.ext (hρ's π hπ) (Prod.ext (hgas π hπ) (hs₀o π hπ))
  have hs'D : s₀ ⊆ D ∪ supp r ∪ supp (𝔸 := 𝔸) z.1 :=
    hs₀D.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have hs'θ : ∀ b ∈ s₀, θ b ∈ Dl ∪ supp (μ • r) ∪ supp (𝔸 := 𝔸) zl.1 := fun b hb =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (hs₀θ b hb))

  have hround : RoundPool τz (θ • σr.withTbl (σr.toTbl.lkIns ℓ (cl'.fml, .held))) σl :=
    ⟨hat.round.pool, hat.round.out, hat.round.tok, hat.round.rest⟩
  have hproph : Proph pre x' :=
    ⟨hat.proph.wait, hat.proph.seen, hat.proph.nodup, hat.proph.apart, hat.proph.made⟩
  have hbdμs : bd (μ s) = θ s := by rw [← FinPerm.mul_apply, hbdμ]
  have he2 : bd • (((fun r => μ • κ (μ⁻¹ • r)) PUnit.unit : Tree (thrSigF 𝔸 Fml S).R Y), μ • pa)
      = θ • (κ PUnit.unit, pa) := by
    have h : θ • ((κ PUnit.unit, pa) : Tree (thrSigF 𝔸 Fml S).R Y × Part 𝔸 W Fml) =
        bd • (μ • (κ PUnit.unit, pa)) := by rw [smul_smul, hbdμ]
    rw [h]
    rfl
  have hrest : BackPool bd σl x' (θ • ρ.setThr s (κ PUnit.unit) pa) := by
    refine ⟨?_, hat.rest.tok, hat.rest.out, hat.rest.rest⟩
    show θ • (ρ.pool.insert s (κ PUnit.unit, pa)) =
      bd • (x.pool.pool.insert (μ s) ((fun r => μ • κ (μ⁻¹ • r)) PUnit.unit, μ • pa))
    rw [FMap.smul_insert, FMap.smul_insert, hpl', hbdμs, he2]
  have hbdn' : bd (μ • ℓ) = μ • ℓ := hμℓ ▸ hbdn
  have hnp' : μ • ℓ ∉ x.priv := hμℓ ▸ hnp
  have htbl : BackTbl bd ∅ σl x'
      ((θ • ρ.setThr s (κ PUnit.unit) pa).withTbl
        (θ • σr.withTbl (σr.toTbl.lkIns ℓ (cl'.fml, .held))).toTbl) := by
    refine ftf_backTbl_update_at hat.tbl hbdn' hx'lk (fun _ _ => rfl) (fun _ _ => Iff.rfl)
      (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun m hm => ?_) (fun m _ => ?_) ?_ ?_
    · show (θ • (σr.toTbl.lkIns ℓ (cl'.fml, .held))).lk.val m = (θ • σr.toTbl).lk.val m
      rw [Tbl.smul_lkIns]
      exact FMap.val_insert_of_ne _ (fun e => hm (e.trans hμℓ.symm)) _
    · show (θ • (σr.toTbl.lkIns ℓ (cl'.fml, .held))).th.val m = (θ • σr.toTbl).th.val m
      rw [Tbl.smul_lkIns]
      rfl
    · have h1 : (bd • x'.pool).lk.val (μ • ℓ) = some (bd • ((μ • cl).fml, LockE.held)) := by
        show (bd • (x.pool.lk.insert (μ • ℓ) ((μ • cl).fml, LockE.held))).val (μ • ℓ) = _
        rw [FMap.smul_val_fixed hbdn', FMap.val_insert_self]; rfl
      show (θ • (σr.toTbl.lkIns ℓ (cl'.fml, .held))).lk.val (μ • ℓ) = _
      rw [h1, Tbl.smul_lkIns]
      dsimp only
      rw [ite_eq_right (by rintro (h | h); exacts [hnp' h, Bool.noConfusion h]), hμℓ]
      show ((θ • σr.toTbl).lk.insert n (θ • (cl'.fml, LockE.held))).val n = σl.lk.val n
      rw [FMap.val_insert_self, hσln]
      show some (θ • cl'.fml, θ • LockE.held) = _
      rw [hθfml]
      rfl
    · have h := hat.tbl.th (μ • ℓ)
      show (θ • (σr.toTbl.lkIns ℓ (cl'.fml, .held))).th.val (μ • ℓ) = _
      rw [Tbl.smul_lkIns]
      exact h

  have hnT : μ • ℓ ∈ tkn x.prod :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (FMap.mem_dom_of_eq_some hcz))
  have htk' : Disjoint (tkn g₁') x.env.free :=
    Finset.disjoint_of_subset_left (fta_tkn_of_strip hstrip hnT) hat.tkFree
  have hacc' : acc = true → F x.env.env := fun h => by
    rw [hat.env]
    exact H.fEq θ hat.fixG o.env (hacc h)
  have hsupp : supp (μ • r) ⊆ x.seen := by
    have hTs := Tbl.supports_lk (Cfg.supports_tbl hI.seenPool) hxlk
    obtain ⟨-, -, hfs⟩ := hTs
    refine supp_subset fun π hπ => ?_
    have h := hfs π hπ
    rw [LockE.smul_free] at h
    exact LockE.free.inj h
  obtain ⟨hmove, hat'⟩ := ftf_fwdAtW_own (x' := x') (σ₂' := σ₂')
    (T₁ := x.pool.toTbl) (k₀ := emp) (k' := x.park) (r' := σ₂'.rest) (g₁' := g₁') (s₁ := μ s)
    (B' := ∅) (N' := supp (μ • r)) H hat.toFwdAtW hfit hrm hMv0 hF hB hFl OwnKind.plain hstl hna
    (join_emp _) (join_emp _) hprod
    (fun s₀ h => ⟨Cfg.supports_tbl h, by rw [supp_emp]; exact Finset.empty_subset _⟩) hx'eq
    hsh hacc' (by rw [Finset.union_empty]; exact hsupp) (Finset.disjoint_empty_left _) hpool
    (hkp hpool) (ho' (hkp hpool)) ho rfl s₀ hs'D hσ's hq's hs'θ hround hproph hrest htbl
    hat.restTbl (fun a ha => hat.thPriv (show a ∈ x.pool.th.dom from ha))
    (shD_lkIns_setThr (σ := x.pool) hat.cpShare (fun m hm => by
      rw [Cfg.part_thr_of htx, Cfg.part_lock_of hxlk] at hm
      exact shD_acq_cells hjl hj₁l hj'l m hm) _) hbj htk'
  exact ⟨θ, pre, gh, x', _, _, hmove, Relation.ReflTransGen.refl, fun _ _ _ => rfl, hat', PreLink.refl⟩

end

end SSA.V76b54c82.SC.Pool
