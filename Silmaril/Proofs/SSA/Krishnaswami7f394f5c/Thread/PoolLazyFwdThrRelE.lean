module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdThrRelD.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdThrRelE
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt)
open _root_.SSA.V13afee2b.SC.Pool (ftrN ftr_prod_rel ftr_shown_eq)
open _root_.SSA.V2a3fbcd1.SC.Pool (BackPool LzSt OwnKind bdPerm bdPerm_apply_of lib_part_supports tkn)
open _root_.SSA.V35c1ddb8.SC.Pool (BackTbl Proph tkn_subset_of_supports)
open _root_.SSA.V6807f849.SC.Pool (FMap.smul_val_fixed)
open _root_.SSA.V76b54c82.SC.Pool (PreLink.refl ftr2_fml_shown ftr2_tbl_at)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn RoundPool)
open _root_.SSA.Vf0941925.SC.Pool (ftf_backTbl_update_at)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_ftr2_copy_ok (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FtrCaseOk M sem E own G Rs F τz d Jr fun θ pre x ℓ _ =>
      ftrN θ pre ℓ ∉ x.priv ∧ x.pool.lk.val (ftrN θ pre ℓ) ≠ none := by
  intro H θ pre gh x D σr σr' q q' B N ℓ r l₀ z l acc hC hat hfit hl hb hacc hMv hF hB _hst hJ ho
    hkp ho'
  cases hl
  obtain ⟨ρ, ga, o⟩ := q
  obtain ⟨ρ', ga', o'⟩ := q'
  have hb0 := hb
  cases hb0 with
  | mk hbs hbj =>
  cases hbs with
  | node hs hn hact =>
  cases hn
  cases hact with
  | release _ cl _ hh hj hlk0 hpR hj0 hj1 =>
  cases hMv with
  | node hE hnew =>
  cases hE with
  | node hpl hT =>
  cases hT with
  | release _ cl' _ hh' hjg hlk' hpR' hjg0 hjg1 =>
  rename_i s p p' T₀ κ p₀ p₁ g₀ g₁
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
  obtain ⟨-, hI⟩ := hat.ftb_inv hpool
  have hprodx : BigJoin (x.pool.part ((Env.liberal M sem E F).part x.env)) x.pool.slots x.prod :=
    hI.prodOk
  set bd : FinPerm 𝔸 := bdPerm pre with hbd
  set μ : FinPerm 𝔸 := bd⁻¹ * θ with hμ
  have hbdμ : bd * μ = θ := by rw [hμ, mul_inv_cancel_left]
  set n : 𝔸 := ftrN θ pre ℓ with hn
  have hμℓ : μ ℓ = n := by rw [hμ, FinPerm.mul_apply]; rfl
  have hpl0 : bd • x.pool.pool = θ • ρ.pool := hat.rest.pool.symm
  have hxpool : x.pool.pool = μ • ρ.pool := by rw [hμ, mul_smul, ← hpl0, inv_smul_smul]
  have htx : x.pool.pool.val (μ s) = some (Tree.node ⟨Sum.inr ThrKind.release, n⟩
      (fun r => μ • κ (μ⁻¹ • r)), μ • p) := by
    rw [hxpool, ← hμℓ]; exact Cfg.pool_smul_node μ hs

  have hjμ : Join (μ • p₀) (cell W n (μ • cl)) (μ • p) := by
    have := NomSepAlg.join_smul μ hj
    rwa [smul_cell, hμℓ] at this
  have hj0μ : Join (μ • r) (μ • p₁) (μ • p₀) := NomSepAlg.join_smul μ hj0
  have hj1μ : Join (μ • p₁) (cell W n ((μ • cl).setHeld false)) (μ • p') := by
    have := NomSepAlg.join_smul μ hj1
    rwa [smul_cell, hμℓ] at this
  have hhμ : (μ • cl).held = true := hh
  obtain ⟨Rx, -, hpx⟩ := Cfg.take_thr hprodx htx
  have hnx : n ∈ tkn x.prod := by
    obtain ⟨cz, hcz, -⟩ := cell_sub (Sub.trans (Sub.of_join_right hjμ) (Sub.of_join_left hpx))
    simp [tkn, FMap.mem_dom_of_eq_some hcz]
  have hnw : n ∉ x.wait := fun h => Finset.disjoint_left.1 hI.tkWait hnx h
  have hns : n ∈ x.seen := tkn_subset_of_supports hI.seenProd hnx
  have hbdn : bd n = n := bdPerm_apply_of
    (fun b hb e => hnw (e ▸ hat.proph.wait b hb))
    (fun b hb e => hat.proph.seen b hb (e ▸ hns))
  have hθℓ : θ ℓ = n := by
    have : bd n = θ ℓ := by rw [hn, ftrN, FinPerm.apply_inv_self]
    rw [← this, hbdn]

  have hfml : cl.fml = cl'.fml := by
    obtain ⟨Rg, -, hpg⟩ := Cfg.take_thr hat.prodR hs
    obtain ⟨Rz, -, hgz⟩ := Cfg.take_env hfit.prod
    have hsub : Sub (cell W ℓ cl) z :=
      Sub.trans (Sub.of_join_right hj) (Sub.trans (Sub.of_join_left hpg) (Sub.of_join_left hgz))
    have hzc : z.2.2.1.val ℓ = some (LCell.full true cl'.fml) := by
      rw [hfit.agree.cells ℓ, hlk']; rfl
    exact (cell_sub_full hsub hzc).1
  obtain ⟨hp, hsome⟩ := hC
  set Rl : Fml := (μ • cl).fml with hRl
  have hL : ((θ • ρ).withTbl (θ • σr).toTbl).lk.val n = some (θ • cl'.fml, LockE.held) := by
    show (θ • σr.lk).val n = _
    rw [← hθℓ]; exact FMap.smul_val_of_some θ hlk'
  obtain ⟨hσl, hheld, -⟩ := ftr2_tbl_at hat.tbl hbdn hp hL
  have hsubc : Sub (cell W n (μ • cl)) x.prod :=
    Sub.trans (Sub.of_join_right hjμ) (Sub.of_join_left hpx)
  have hcfml : Rl = θ • cl'.fml := ftr2_fml_shown hFl hσl hp hheld hsubc
  obtain ⟨⟨R₀, e₁⟩, hxn⟩ := Option.ne_none_iff_exists'.1 hsome
  have he₁ : e₁ = .held := by
    have := hheld _ hxn
    cases e₁ with
    | held => rfl
    | free _ => cases this
  subst he₁
  have hR₀ : R₀ = Rl := by
    rw [hcfml]; exact (hat.cpHeld n R₀ hxn hp _ _ hσl).symm
  subst hR₀
  have hT₁lk : x.pool.lk.val n = some (Rl, .held) := hxn
  set L₁ : FMap 𝔸 (Fml × LockE (Part 𝔸 W Fml)) := x.pool.lk with hL₁
  have hT₁ne : ∀ m, m ≠ n → L₁.val m = x.pool.lk.val m := fun m _ => rfl
  have hkind : OwnKind x.pool x.priv (μ s) ⟨L₁, x.pool.th⟩ emp := OwnKind.plain
  have hsupT : ∀ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) x.pool →
      Supports (↑s₀ : Set 𝔸) (⟨L₁, x.pool.th⟩ : Tbl 𝔸 W Fml) := fun s₀ h => Cfg.supports_tbl h
  have hprod1 : BigJoin ((x.pool.withTbl ⟨L₁, x.pool.th⟩).part ((Env.liberal M sem E F).part x.env))
      (x.pool.withTbl ⟨L₁, x.pool.th⟩).slots x.prod := hprodx
  have hold : n ∈ x.priv ∨ ∀ e, x.pool.lk.val n = some e → e.2.isHeld = true := Or.inr hheld
  have hins : ∀ e', L₁.insert n e' = x.pool.lk.insert n e' := fun e' => rfl
  set T₁ : Tbl 𝔸 W Fml := ⟨L₁, x.pool.th⟩ with hT₁

  have hTl : TAct sem T₁ (μ • p) (.release n (μ • r)) (T₁.lkIns n (Rl, .free (μ • r))) (μ • p') :=
    TAct.release n (μ • cl) (μ • r) hhμ hjμ hT₁lk (hsem μ _ _ hpR) hj0μ hj1μ
  have hstl : Step M sem (x.pool.withTbl T₁) ((Env.liberal M sem E F).part x.env) (μ s) ∅ ∅
      (((x.pool.withTbl T₁).withTbl (T₁.lkIns n (Rl, .free (μ • r)))).setThr (μ s)
        ((fun r => μ • κ (μ⁻¹ • r)) PUnit.unit) (μ • p')) :=
    Step.release (σ := x.pool.withTbl T₁) htx hTl
  obtain ⟨cz, hcz, hczh, hprod⟩ := ftr_prod_rel (σ := x.pool.withTbl T₁)
    (c' := (fun r => μ • κ (μ⁻¹ • r)) PUnit.unit) hprod1 htx hT₁lk hjμ hhμ hj0μ hj1μ Rl
  set σ₂' : Cfg 𝔸 S W Fml Y := ((x.pool.withTbl T₁).withTbl (T₁.lkIns n (Rl, .free (μ • r)))).setThr
    (μ s) ((fun r => μ • κ (μ⁻¹ • r)) PUnit.unit) (μ • p') with hσ₂'
  set zb : Part 𝔸 W Fml :=
    (x.prod.1, x.prod.2.1, x.prod.2.2.1.insert n (cz.setHeld false), x.prod.2.2.2) with hzb
  set x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q) :=
    ⟨σ₂'.setRest σ₂'.rest, zb, x.env, x.wait, x.priv ∪ ∅, x.bound, x.seen ∪ ∅, x.park⟩ with hx'
  have hpriv' : x'.priv = x.priv := Finset.union_empty _
  have hxlk' : x'.pool.lk = L₁.insert n (Rl, .free (μ • r)) := rfl
  have hsh : (shown x') = (shown x) :=
    ftr_shown_eq (x := x) (x' := x') (hins _) rfl hpriv' hcz hczh rfl hold
  have hna : ∀ (k : S.Kind) (v : S.Arg k)
      (κ' : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R Y) (p'' : Part 𝔸 W Fml),
      x.pool.pool.val (μ s) ≠ some (Tree.node ⟨.inl k, v⟩ κ', p'') := fun k v κ' p'' h => by
    rw [htx] at h
    have := congrArg ActSig.Act.kind (Tree.node_act_inj (Prod.mk.inj (Option.some.inj h)).1)
    cases this

  have hbs : BStep M sem ρ s ∅ ∅ (.node (.release ℓ r)) (ρ.setThr s (κ PUnit.unit) p') :=
    BStep.node hs NodeOf.release (TAct.release ℓ cl r hh hj hlk0 hpR hj0 hj1)
  have hMv0 : Move sem σr ga (.node (.release ℓ r))
      (σr.withTbl (σr.toTbl.lkIns ℓ (cl'.fml, .free r))) ga' :=
    Move.node (EAct.node hpl (TAct.release ℓ cl' r hh' hjg hlk' hpR' hjg0 hjg1)) hnew
  have hrm : (Env.goOn M sem E F d).move (ρ, ga, o) ∅ ∅ (.node (.release ℓ r)) acc
      (ρ.setThr s (κ PUnit.unit) p', ga', o) :=
    Or.inl ⟨RsThr.thr (LRel.node _) hb, hacc⟩

  obtain ⟨s₀, hs₀D, hs₀σ, hs₀q, hs₀θ⟩ := hat.names
  have hs₀ρ : Supports (↑s₀ : Set 𝔸) ρ := fun π hπ =>
    congrArg (fun q : (Env.goOn M sem E F d).Q => q.1) (hs₀q π hπ)
  have hs₀o : Supports (↑s₀ : Set 𝔸) o := fun π hπ =>
    congrArg (fun q : (Env.goOn M sem E F d).Q => q.2.2) (hs₀q π hπ)
  obtain ⟨hρ's, hl₀s⟩ := BStep.supports hW H.back.pers H.back.noInv hbs hs₀ρ
  have hgiv : (MvLbl.node (Lbl.release ℓ r) : MvLbl 𝔸 W Fml Y).given = ∅ := rfl
  rw [hgiv, Finset.union_empty, Finset.union_empty] at hρ's hl₀s
  have hσ's : Supports (↑s₀ : Set 𝔸) (σr.withTbl (σr.toTbl.lkIns ℓ (cl'.fml, .free r))) :=
    hMv0.supports hs₀σ (by have h := MvLbl.supports_iff.1 hl₀s; exact h)
  have hgas : Supports (↑s₀ : Set 𝔸) ga' :=
    Cfg.supports_prod hρ's (lib_part_supports hs₀o) hbj
  have hq's : Supports (↑s₀ : Set 𝔸)
      ((ρ.setThr s (κ PUnit.unit) p', ga', o) : (Env.goOn M sem E F d).Q) := fun π hπ =>
    Prod.ext (hρ's π hπ) (Prod.ext (hgas π hπ) (hs₀o π hπ))
  have hs'D : s₀ ⊆ D ∪ ∅ ∪ supp (𝔸 := 𝔸) z.1 :=
    hs₀D.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have hs'θ : ∀ b ∈ s₀, θ b ∈ Dl ∪ ∅ ∪ supp (𝔸 := 𝔸) zl.1 := fun b hb =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (hs₀θ b hb))

  have hround : RoundPool τz (θ • σr.withTbl (σr.toTbl.lkIns ℓ (cl'.fml, .free r))) σl :=
    ⟨hat.round.pool, hat.round.out, hat.round.tok, hat.round.rest⟩
  have hproph : Proph pre x' :=
    ⟨hat.proph.wait, fun b hb h => hat.proph.seen b hb (Finset.union_empty x.seen ▸ h),
      hat.proph.nodup, hat.proph.apart, hat.proph.made⟩
  have hbdμs : bd (μ s) = θ s := by rw [← FinPerm.mul_apply, hbdμ]
  have he2 : bd • (((fun r => μ • κ (μ⁻¹ • r)) PUnit.unit : Tree (thrSigF 𝔸 Fml S).R Y),
      μ • p') = θ • (κ PUnit.unit, p') := by
    show (bd • (μ • κ PUnit.unit), bd • (μ • p')) = (θ • κ PUnit.unit, θ • p')
    rw [smul_smul, smul_smul, hbdμ]
  have hrest : BackPool bd σl x' (θ • ρ.setThr s (κ PUnit.unit) p') := by
    refine ⟨?_, hat.rest.tok, hat.rest.out, ?_⟩
    · show θ • (ρ.pool.insert s (κ PUnit.unit, p')) =
        bd • (x.pool.pool.insert (μ s) ((fun r => μ • κ (μ⁻¹ • r)) PUnit.unit, μ • p'))
      rw [FMap.smul_insert, FMap.smul_insert, hpl0, hbdμs, he2]
    · obtain ⟨r₀, ph, hr₀, hph, hrr⟩ := hat.rest.rest
      refine ⟨r₀, ph, hr₀, ?_, hrr⟩
      show BigJoin (fun a => ((x.pool.th.val a).map fun e => e.2.part).getD emp)
        (x.pool.th.dom.filter fun a => a ∉ x.priv ∪ ∅ ∧ a ∉ σl.th.dom) ph
      rw [Finset.union_empty]
      exact hph

  have hR : (bd • x'.pool).lk.val n = some (θ • (cl'.fml, LockE.free r)) := by
    show (bd • x'.pool.lk).val n = _
    rw [FMap.smul_val_fixed hbdn x'.pool.lk, hxlk', FMap.val_insert_self, Option.map_some]
    congr 1
    refine Prod.ext ?_ ?_
    · show bd • (μ • cl.fml) = θ • cl'.fml
      rw [smul_smul, hbdμ, hfml]
    · show LockE.free (bd • (μ • r)) = LockE.free (θ • r)
      rw [smul_smul, hbdμ]
  have htbl : BackTbl bd ∅ σl x'
      ((θ • ρ.setThr s (κ PUnit.unit) p').withTbl
        (θ • σr.withTbl (σr.toTbl.lkIns ℓ (cl'.fml, .free r))).toTbl) := by
    refine ftf_backTbl_update_at hat.tbl hbdn
      (fun m hm => by rw [hxlk', FMap.val_insert_of_ne _ hm])
      (fun m _ => rfl) (fun m _ => by rw [hpriv']) (fun m _ => Iff.rfl) (fun m _ => Iff.rfl)
      (fun m hm => by
        show (θ • (σr.toTbl.lkIns ℓ (cl'.fml, .free r))).lk.val m = (θ • σr.toTbl).lk.val m
        rw [Tbl.smul_lkIns, hθℓ]
        exact FMap.val_insert_of_ne _ hm _)
      (fun m _ => rfl) ?_ ?_
    · show (θ • (σr.toTbl.lkIns ℓ (cl'.fml, .free r))).lk.val n = _
      rw [Tbl.smul_lkIns, hθℓ, hR]
      show ((θ • σr.toTbl).lk.insert n (θ • (cl'.fml, LockE.free r))).val n = _
      rw [FMap.val_insert_self]
      exact (ite_eq_left (Or.inr rfl)).symm
    · rw [hpriv']
      exact hat.tbl.th n
  have hthPriv : x'.pool.th.dom ⊆ x'.priv := fun a ha => by
    rw [hpriv']; exact hat.thPriv (show a ∈ x.pool.th.dom from ha)

  have hcpShare := shC_release (σ' := x'.pool) (priv' := x'.priv) ((Env.liberal M sem E F).part x'.env)
    hat.cpShare (fun _ h => Finset.mem_union_left _ h) htx hjμ hj0μ hj1μ hheld rfl
    (by rw [hxlk', FMap.val_insert_self]) (fun m hm => by rw [hxlk', FMap.val_insert_of_ne _ hm])
    rfl rfl rfl

  have htkn : tkn zb = tkn x.prod := by
    simp only [tkn, zb, FMap.dom_insert, Finset.insert_eq_of_mem (FMap.mem_dom_of_eq_some hcz)]
  have htk' : Disjoint (tkn zb) x.env.free := by rw [htkn]; exact hat.tkFree
  have hacc' : acc = true → F x.env.env := fun h => by
    rw [hat.env]
    exact H.fEq θ hat.fixG o.env (hacc h)
  obtain ⟨hmove, hat''⟩ := ftf_fwdAtW_own (x' := x') (σ₂' := σ₂') (T₁ := T₁) (k₀ := emp)
    (k' := x.park) (r' := σ₂'.rest) (g₁' := zb) (s₁ := μ s) (B' := ∅) (N' := ∅)
    H hat.toFwdAtW hfit hrm hMv0 hF hB hFl hkind hstl hna (join_emp _) (join_emp _) hprod
    (fun s₀ h => ⟨hsupT s₀ h, by rw [supp_emp]; exact Finset.empty_subset _⟩) rfl
    hsh hacc' (Finset.empty_subset _) (Finset.disjoint_empty_left _) hpool (hkp hpool)
    (ho' (hkp hpool)) ho rfl s₀ hs'D hσ's hq's hs'θ hround hproph hrest htbl hat.restTbl
    hthPriv hcpShare hbj htk'
  refine fwdMoveTo_of_W (fwdFlushOk E own G Rs F τz d Jr) H
    ⟨θ, pre, gh, x', _, _, hmove, LzStepTo.quiet rfl ?_, Relation.ReflTransGen.refl,
      fun b _ _ => rfl, hat'', MvRec.ofThr PreLink.refl ?_ fun b hb => ?_⟩
  · show (shown x').2 = (shown x).2
    rw [hsh]
  · exact Finset.subset_union_left
  · left
    simp only [Cfg.setThr,
      FMap.dom_insert, Finset.mem_insert] at hb ⊢
    rcases hb with rfl | hb
    · exact FMap.mem_dom_of_eq_some (by assumption)
    · exact hb

theorem proof_ftrFlushOk (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FtrFlushOk M sem E own G Rs F τz d Jr := by
  intro H θ pre gh x D σr σr' q q' B N ℓ r l₀ z l acc hC
  exact proof_ftr2_copy_ok (M := M) (sem := sem) E own G Rs F τz d Jr H θ pre gh x D σr σr' q q' B N
    ℓ r l₀ z l acc ⟨hC.1, hC.2.1⟩

theorem proof_ftrCopyDirtyOk (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FtrCopyDirtyOk M sem E own G Rs F τz d Jr := by
  intro H θ pre gh x D σr σr' q q' B N ℓ r l₀ z l acc hC
  exact proof_ftr2_copy_ok (M := M) (sem := sem) E own G Rs F τz d Jr H θ pre gh x D σr σr' q q' B N
    ℓ r l₀ z l acc ⟨hC.1, hC.2.1⟩

theorem proof_fwdThrReleaseOk' (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FwdThrReleaseOk M sem E own G Rs F τz d Jr :=
  fwdThrReleaseOk E own G Rs F τz d Jr (proof_ftrCopyDirtyOk E own G Rs F τz d Jr)
    (ftrOutOk E own G Rs F τz d Jr) (proof_ftrFlushOk E own G Rs F τz d Jr)
    (ftrPrivTkOk E own G Rs F τz d Jr)

end

end SSA.V7f394f5c.SC.Pool
