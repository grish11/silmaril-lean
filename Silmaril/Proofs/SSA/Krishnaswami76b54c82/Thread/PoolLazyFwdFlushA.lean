module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdShareA.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdStepSkel.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdW.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdFlushA
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt LibSt.supports_iff markHeld stripTok)
open _root_.SSA.V086d6bf5.SC.Pool (fwd_move_keys fwd_move_slotFree fwdk_keyFree fwdk_keys_of)
open _root_.SSA.V15c66f83.SC.Pool (RoundPool.out_empty)
open _root_.SSA.V292a0645.SC.Pool (supports_lzOf)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzPub LzSt LzSt.supports_iff bdPerm tkn tkn_subset_of_join)
open _root_.SSA.V3d458426.SC.Pool (fwdp_move fwdp_move_lk)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.V6807f849.SC.Pool (mem_tkn_cell stripTok_eq_of_disjoint stripTok_join sub_of_slot)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn LibSt.noFree LzSt.noFree)
open _root_.SSA.Ve2a996fe.SC.Pool (BackInv Env.lazyOf LzSt.shown_cell LzSt.shown_cell_val)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
private theorem ffl_cell_none {Q : Type u} {x : LzSt 𝔸 S W Fml Y Q} {p : Part 𝔸 W Fml} {a : 𝔸}
    (hpH : ∀ ℓ' ∈ p.2.2.1.dom, ℓ' ∉ x.priv → ∀ (R' : Fml) (p' : Part 𝔸 W Fml),
      x.pool.lk.val ℓ' ≠ some (R', .free p'))
    (ha : a ∉ x.priv) (hf : (x.pool.lk.val a).map (fun e => e.2.isHeld) = some false) :
    p.2.2.1.val a = none := by
  obtain ⟨e, he, hfe⟩ := Option.map_eq_some_iff.1 hf
  obtain ⟨R', le⟩ := e
  cases le with
  | held => exact absurd hfe (by simp [LockE.isHeld])
  | free p' =>
    by_contra hne
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hne
    exact hpH a (FMap.mem_dom_of_eq_some hc) ha R' p' he

theorem proof_ffl_release_parts {Q : Type u} (x y : LzSt 𝔸 S W Fml Y Q) {ℓ : 𝔸} {R : Fml}
    {p : Part 𝔸 W Fml} {c₀ : LCell Fml}
    (hlk : x.pool.lk.val ℓ = some (R, .free p)) (hℓP : ℓ ∉ x.priv)
    (hyl : y.pool.lk = x.pool.lk.erase ℓ) (hyP : y.priv = x.priv)
    (hJ : Join y.prod p x.prod) (hc : x.prod.2.2.1.val ℓ = some c₀) (hc0 : c₀.held = false)
    (hpP : Disjoint (tkn p) x.priv)
    (hpH : ∀ ℓ' ∈ p.2.2.1.dom, ℓ' ∉ x.priv → ∀ (R' : Fml) (p' : Part 𝔸 W Fml),
      x.pool.lk.val ℓ' ≠ some (R', .free p')) :
    ∃ p₀ p₁ : Part 𝔸 W Fml, Join p₀ (cell W ℓ (c₀.setHeld true)) (shown x) ∧ Join p p₁ p₀ ∧
      Join p₁ (cell W ℓ ((c₀.setHeld true).setHeld false)) (shown y) := by
  have hfℓ : (x.pool.lk.val ℓ).map (fun e => e.2.isHeld) = some false := by
    rw [hlk]; rfl
  have hpℓ : p.2.2.1.val ℓ = none := ffl_cell_none hpH hℓP hfℓ
  have hsx : (shown x).2.2.1.val ℓ = some (c₀.setHeld true) := by
    rw [LzSt.shown_cell x hlk rfl hℓP, hc]; rfl
  have hyℓ : y.pool.lk.val ℓ = none := by rw [hyl, FMap.val_erase_self]
  have hcy : x.prod.2.2.1.val = y.prod.2.2.1.val ∨ True := Or.inr trivial
  clear hcy
  have hyc : ∀ a, p.2.2.1.val a = none → y.prod.2.2.1.val a = x.prod.2.2.1.val a := fun a ha =>
    (FMap.join_val_right_none hJ.2.2.1 ha).symm
  have hsy : (shown y).2.2.1.val ℓ = some c₀ := by
    rw [LzSt.shown_cell_val, hyP, ite_eq_right hℓP, hyℓ]
    simp only [Option.map_none, reduceCtorEq, ite_false]
    rw [hyc ℓ hpℓ, hc]
  have hcc : (c₀.setHeld true).setHeld false = c₀ := LCell.ext rfl hc0.symm rfl
  rw [hcc]
  refine ⟨((shown x).1, (shown x).2.1, (shown x).2.2.1.erase ℓ, (shown x).2.2.2),
    ((shown y).1, (shown y).2.1, (shown y).2.2.1.erase ℓ, (shown y).2.2.2),
    join_cell_erase hsx, ?_, join_cell_erase hsy⟩
  have hS := stripTok_join (P := x.priv) hJ
  rw [stripTok_eq_of_disjoint hpP] at hS
  have hS' := join_comm hS
  obtain ⟨h0, h1, h2, h3⟩ := part_join_iff.1 hS'
  refine part_join_iff.2 ⟨h0, ?_, ?_, ?_⟩
  · show Join p.2.1 (y.prod.2.1.without y.priv) (x.prod.2.1.without x.priv)
    rw [hyP]; exact h1
  · refine FMap.join_iff.2 fun a => ?_
    by_cases haℓ : a = ℓ
    · subst haℓ
      show OJoin (p.2.2.1.val a) (((shown y).2.2.1.erase a).val a) (((shown x).2.2.1.erase a).val a)
      rw [hpℓ, FMap.val_erase_self, FMap.val_erase_self]
      exact OJoin.none_left _
    show OJoin (p.2.2.1.val a) (((shown y).2.2.1.erase ℓ).val a) (((shown x).2.2.1.erase ℓ).val a)
    rw [FMap.val_erase_of_ne _ haℓ, FMap.val_erase_of_ne _ haℓ, LzSt.shown_cell_val,
      LzSt.shown_cell_val, hyP, hyl, FMap.val_erase_of_ne _ haℓ]
    by_cases haP : a ∈ x.priv
    · rw [ite_eq_left haP, ite_eq_left haP]
      have : p.2.2.1.val a = none :=
        FMap.val_eq_none fun h => Finset.disjoint_left.1 hpP (mem_tkn_cell h) haP
      rw [this]
      exact OJoin.none_left _
    rw [ite_eq_right haP, ite_eq_right haP]
    by_cases hf : (x.pool.lk.val a).map (fun e => e.2.isHeld) = some false
    · rw [ite_eq_left hf, ite_eq_left hf]
      have hpa := ffl_cell_none hpH haP hf
      rw [hpa, hyc a hpa]
      exact OJoin.none_left _
    · rw [ite_eq_right hf, ite_eq_right hf]
      exact OJoin.comm (hJ.2.2.1 a)
  · show Join p.2.2.2 (y.prod.2.2.2.without y.priv) (x.prod.2.2.2.without x.priv)
    rw [hyP]; exact h3

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_ffl_supports_noFree {Q : Type u} [MulAction (FinPerm 𝔸) Q] {s : Finset 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q)} (h : Supports (↑s : Set 𝔸) x) :
    Supports (↑s : Set 𝔸) (LzSt.noFree x) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := LzSt.supports_iff.1 h
  obtain ⟨e1, e2, e3, -, e5⟩ := LibSt.supports_iff.1 h3
  exact LzSt.supports_iff.2 ⟨h1, h2, LibSt.supports_iff.2 ⟨e1, e2, e3, Finset.empty_subset _, e5⟩,
    h4, h5, h6, h7, h8⟩

theorem proof_ffl_tkn_shown_priv {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
    {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
    {Q : Type u} (x : LzSt 𝔸 S W Fml Y Q) :
    Disjoint (tkn (shown x)) x.priv := by
  rw [Finset.disjoint_left]
  intro a ha hp
  simp only [tkn, shown, markHeld, stripTok, FMap.mapOn, FMap.without, Finset.mem_union,
    Finset.mem_sdiff] at ha
  tauto

theorem proof_ffl_tkn_shown_sub {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
    {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
    {Q : Type u} (x : LzSt 𝔸 S W Fml Y Q) : tkn (shown x) ⊆ tkn x.prod := by
  intro a ha
  simp only [tkn, shown, markHeld, stripTok, FMap.mapOn, FMap.without, Finset.mem_union,
    Finset.mem_sdiff] at ha ⊢
  tauto

theorem proof_ffl_step {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {Jr : Zr → Part 𝔸 W Fml → Prop}
    (H : FwdHyp M sem E own G Rs F τz d Jr) {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)}
    {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {Dl : Finset 𝔸} {σl : Cfg 𝔸 S W Fml Z}
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r (Dl, σl, Sum.inl x))
    {ℓ : 𝔸} {R : Fml} {p : Part 𝔸 W Fml} (hlk : x.pool.lk.val ℓ = some (R, .free p))
    (hℓP : ℓ ∉ x.priv)
    (h1 : Disjoint (MvLbl.node (.release ℓ p) : MvLbl 𝔸 W Fml Z).names (x.wait ∪ x.env.free))
    (h2 : ∀ (ℓ' : 𝔸) (R' : Fml) (p' : Part 𝔸 W Fml), ℓ' ∈ p.2.2.1.dom → ℓ' ∉ x.priv →
      x.pool.lk.val ℓ' ≠ some (R', .free p')) :
    ∃ (x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
      (l₁ : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q),
      (sys M sem (Env.lazyOf M sem E G Rs F)).move (Dl, σl, Sum.inl x) false l₁ ∧
      x₁.pool.lk.dom.card < x.pool.lk.dom.card ∧
      FwdAtW M sem E own G Rs F τz d θ pre gh x₁ r l₁ := by
  obtain ⟨hne, hro, hI⟩ : r.2.2.1.pool ≠ FMap.empty ∧ r.2.1.out = FMap.empty ∧
      BackInv (Q := E.Q) sem own G gh Dl σl (LzSt.noFree x)
        ((Env.liberal M sem E F).part x.env) (E.part x.env.env) := by
    rcases hat.phase with ⟨-, g, sn, hx, -⟩ | h
    · exfalso
      have e : x.pool.lk = FMap.empty := by rw [hx]; rfl
      rw [e, FMap.val_empty] at hlk
      exact absurd hlk (by simp)
    · exact h

  have hnm : (MvLbl.node (.release ℓ p) : MvLbl 𝔸 W Fml Z).names = {ℓ} ∪ supp p := rfl
  have hℓn : ℓ ∈ (MvLbl.node (.release ℓ p) : MvLbl 𝔸 W Fml Z).names := by
    rw [hnm]; exact Finset.mem_union_left _ (Finset.mem_singleton_self ℓ)
  have hpn : supp p ⊆ (MvLbl.node (.release ℓ p) : MvLbl 𝔸 W Fml Z).names := by
    rw [hnm]; exact Finset.subset_union_right
  have hnW : Disjoint (MvLbl.node (.release ℓ p) : MvLbl 𝔸 W Fml Z).names x.wait :=
    h1.mono_right Finset.subset_union_left
  have hnF : Disjoint (MvLbl.node (.release ℓ p) : MvLbl 𝔸 W Fml Z).names x.env.free :=
    h1.mono_right Finset.subset_union_right
  have hℓW : ℓ ∉ x.wait := Finset.disjoint_left.1 hnW hℓn
  have hpW : Disjoint (supp p) x.wait := hnW.mono_left hpn

  have hσs : Supports (↑x.seen : Set 𝔸) x.pool := hI.seenPool
  obtain ⟨hℓs, hRs, hfr⟩ := Tbl.supports_lk (Cfg.supports_tbl hσs) hlk
  have hps : supp p ⊆ x.seen := LockE.supp_of_free hfr
  have hns : (MvLbl.node (.release ℓ p) : MvLbl 𝔸 W Fml Z).names ⊆ x.seen := by
    rw [hnm]; exact Finset.union_subset (Finset.singleton_subset_iff.2 hℓs) hps
  have hseq : x.seen ∪ (MvLbl.node (.release ℓ p) : MvLbl 𝔸 W Fml Z).names = x.seen :=
    Finset.union_eq_left.2 hns

  have hR2 : σl.lk.val ℓ = some (R, .held) := hI.cpLk ℓ R p hlk hℓP
  obtain ⟨c₀, hc₀, hc₀h⟩ := hI.cpFree ℓ R p hlk hℓP
  have hP := hat.proph
  have hρℓ : bdPerm pre ℓ = ℓ := hP.fix hℓs hℓW
  have hρp : bdPerm pre • p = p := hP.fix_smul (supp_supports p) hps hpW
  obtain ⟨sc, hsc, hscd⟩ := hI.conf
  have hRsc : supp R ⊆ sc := (Tbl.supports_lk (Cfg.supports_tbl hsc) hR2).2.1
  have hρR : bdPerm pre • R = R := hP.fix_smul (supp_supports R) hRs
    (Finset.disjoint_left.2 fun a ha hv =>
      Finset.disjoint_left.1 hscd (hRsc ha) (Finset.mem_union_left _ hv))
  have hv : (bdPerm pre • x.pool).lk.val ℓ = some (R, .free p) := by
    have := FMap.smul_val_of_some (bdPerm pre) hlk
    rw [hρℓ, Prod.smul_mk, LockE.smul_free, hρR, hρp] at this
    exact this
  have hℓdom : ℓ ∈ x.pool.lk.dom := FMap.mem_dom_of_eq_some hlk
  have hpk : ℓ ∉ x.park.2.2.1.dom := fun h => (hI.deadLk ℓ h).1 hℓdom
  have hrl : ((θ • r.2.2.1).withTbl (θ • r.2.1).toTbl).lk.val ℓ = some (R, .free p) := by
    have h0 := hat.tbl.lk ℓ
    rw [hv] at h0
    dsimp only at h0
    rw [ite_eq_left (show ℓ ∈ x.priv ∨ (LockE.free p).isHeld = false from Or.inr rfl)] at h0
    exact h0
  have hpR : p ∈ sem R := by
    obtain ⟨zr, hzr⟩ := hat.fitR
    exact (hzr.smul H.back.semEq θ).good.free ℓ R p hrl
  have hpP : Disjoint (tkn p) x.priv := hat.privLk ℓ R .held hR2 p hpR

  have hprod : BigJoin (x.pool.part ((Env.liberal M sem E F).part x.env)) x.pool.slots x.prod :=
    hI.prodOk
  obtain ⟨g₁', hg₁', hjr⟩ := hprod.take (Cfg.lock_mem_slots.2 hℓdom)
  rw [Cfg.part_lock_of hlk] at hjr
  have hprod1 : BigJoin ((x.pool.withTbl (x.pool.toTbl.lkDel ℓ)).part
      ((Env.liberal M sem E F).part x.env)) (x.pool.withTbl (x.pool.toTbl.lkDel ℓ)).slots g₁' := by
    rw [Cfg.slots_lkDel, Cfg.part_lkDel]
    exact hg₁'.congr fun i hi => (Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _).symm

  let x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q) :=
    ⟨x.pool.withTbl (x.pool.toTbl.lkDel ℓ), g₁', x.env, x.wait, x.priv, x.bound,
      x.seen ∪ (MvLbl.node (.release ℓ p) : MvLbl 𝔸 W Fml Z).names, x.park⟩
  have hJ : Join x₁.prod p x.prod := join_comm hjr
  obtain ⟨p₀, p₁, hj0, hj1, hj2⟩ := proof_ffl_release_parts x x₁ hlk hℓP rfl rfl hJ hc₀ hc₀h hpP
    fun ℓ' hd hP' R' p' => h2 ℓ' R' p' hd hP'

  obtain ⟨z, hz⟩ := hat.fitL
  have hsubz : Sub (shown x) z := by
    have := sub_of_slot hz.prod (i := Slot.env) Cfg.env_mem_slots
    exact this
  have hzℓ : z.2.2.1.val ℓ = some (LCell.full true R) := by
    have := hz.agree.cells ℓ
    rw [show σl.toTbl.lk.val ℓ = some (R, .held) from hR2] at this
    exact this
  have hfml : (c₀.setHeld true).fml = R :=
    (cell_sub_full ((Sub.of_join_right hj0).trans hsubz) hzℓ).1
  have hlkσ : σl.toTbl.lk.val ℓ = some ((c₀.setHeld true).fml, .held) := by
    rw [hfml]; exact hR2
  have htact : TAct sem σl.toTbl (shown x) (.release ℓ p)
      (σl.toTbl.lkIns ℓ ((c₀.setHeld true).fml, .free p)) (shown x₁) :=
    TAct.release ℓ (c₀.setHeld true) p rfl hj0 hlkσ (by rw [hfml]; exact hpR) hj1 hj2
  have hmove : Move sem σl (shown x) (.node (.release ℓ p))
      (σl.withTbl (σl.toTbl.lkIns ℓ ((c₀.setHeld true).fml, .free p))) (shown x₁) :=
    Move.node (EAct.node trivial htact) (Finset.disjoint_empty_left _)
  obtain ⟨z', hz'⟩ := TAct.fitsAt_env htact trivial hz

  have hpub : LzPub sem (Env.liberal M sem E F) x (.node (.release ℓ p) : MvLbl 𝔸 W Fml Z) x₁ :=
    LzPub.rel hlk hℓP hprod1
  have hlz : (Env.lazyOf M sem E G Rs F).move (Sum.inl x) ∅ ∅ (.node (.release ℓ p)) false
      (Sum.inl x₁) := by
    show (_ ∨ _ ∨ _) ∧ _
    refine ⟨Or.inr (Or.inl ⟨hpub, rfl, rfl, rfl, hnF⟩), hnW, hnW, Finset.empty_subset _, ?_⟩
    intro a p' he
    cases he
  have hmv : (sys M sem (Env.lazyOf M sem E G Rs F)).move (Dl, σl, Sum.inl x) false
      (Dl ∪ ∅ ∪ supp z.1, σl.withTbl (σl.toTbl.lkIns ℓ ((c₀.setHeld true).fml, .free p)),
        Sum.inl x₁) :=
    EMove.mk hz hlz hmove ⟨z', hz'⟩ (Finset.disjoint_empty_left _)
  refine ⟨x₁, _, hmv, ?_, ?_⟩
  · show (x.pool.lk.erase ℓ).dom.card < _
    rw [FMap.dom_erase]
    exact Finset.card_erase_lt_of_mem hℓdom

  have hKx : Supports (↑Dl : Set 𝔸) x :=
    supports_lzOf (Q := LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) hat.knownL.state
  have hpubN : LzPub sem (Env.liberal M sem E F) (LzSt.noFree x) (.node (.release ℓ p) : MvLbl 𝔸 W Fml Z)
      (SSA.Vc314fd3e.SC.Pool.LzSt.noFree x₁) := by
    have h : LzPub sem (Env.liberal M sem E F)
        ⟨x.pool, x.prod, (LibSt.noFree x.env), x.wait, x.priv, x.bound, x.seen, x.park⟩
        (.node (.release ℓ p) : MvLbl 𝔸 W Fml Z)
        ⟨x.pool.withTbl (x.pool.toTbl.lkDel ℓ), g₁', (LibSt.noFree x.env), x.wait, x.priv, x.bound,
          x.seen ∪ (MvLbl.node (.release ℓ p) : MvLbl 𝔸 W Fml Z).names, x.park⟩ :=
      LzPub.rel hlk hℓP hprod1
    exact h
  have hlo : σl.out = FMap.empty := (RoundPool.out_empty hat.round) hro
  have hI' := backInv_pub (F := F) H.back hpubN (Finset.disjoint_empty_right _) hI
    hat.knownL.pool (proof_ffl_supports_noFree hKx) hz hnW hnW hmove (Finset.disjoint_empty_left _)
    hlo hlo rfl rfl
  have hmade0 : (MvLbl.node (.release ℓ p) : MvLbl 𝔸 W Fml Z).made = ∅ := rfl
  have hg0 : Disjoint (tkn (shown x)) x.priv := proof_ffl_tkn_shown_priv x
  have hx₁seen : x₁.seen = x.seen := hseq
  have hJtk : tkn x₁.prod ⊆ tkn x.prod := tkn_subset_of_join hJ
  refine
    { fixG := hat.fixG
      names := by
        obtain ⟨s, hs, h1, h2, h3⟩ := hat.names
        exact ⟨s, hs, h1, h2, fun a ha => Finset.subset_union_left.trans
          Finset.subset_union_left (h3 a ha)⟩
      restOut := hat.restOut
      gKnown := hat.gKnown
      st := rfl
      env := hat.env
      round := ⟨hat.round.pool, hat.round.out, hat.round.tok, hat.round.rest⟩
      proph := ⟨hat.proph.wait, fun b hb h => hat.proph.seen b hb (hx₁seen ▸ h),
        hat.proph.nodup, hat.proph.apart, hat.proph.made⟩
      every := hat.every
      preFst := hat.preFst
      rest := ⟨hat.rest.pool, hat.rest.tok, hat.rest.out, hat.rest.rest⟩
      tbl := ⟨fun ℓ' => ?_, hat.tbl.th⟩
      restTbl := hat.restTbl
      prodR := hat.prodR
      phase := Or.inr ⟨hne, hro, hI'⟩
      libFree := hat.libFree
      tkFree := hat.tkFree.mono_left hJtk
      gFree := hat.gFree
      keyFree := fwdk_keyFree (fwd_move_keys hmove) hat.keyFree
        (by rw [hmade0]; exact Finset.disjoint_empty_left _)
      slotFree := fwd_move_slotFree hmove hz ⟨z', hz'⟩ (fwdk_keys_of hat.keyFree) hat.slotFree
        (by rw [hmade0]; exact Finset.disjoint_empty_left _)
      privTk := hat.privTk
      freeSeen := hat.freeSeen.trans Finset.subset_union_left
      freeWait := hat.freeWait
      pcFreeL := hat.pcFreeL
      slotPriv := fwd_move_slotFree hmove hz ⟨z', hz'⟩ hat.priv_keys hat.slotPriv
        (by rw [hmade0]; exact Finset.disjoint_empty_left _)
      privLk := (fwdp_move H.back.tokSame hmove ⟨hat.privLk, hat.privTh⟩ hg0
        (by rw [hmade0]; exact Finset.disjoint_empty_left _)).1
      privTh := (fwdp_move H.back.tokSame hmove ⟨hat.privLk, hat.privTh⟩ hg0
        (by rw [hmade0]; exact Finset.disjoint_empty_left _)).2
      cpHeld := fun ℓ' R' hO hA R'' e hl => by
        have hne : ℓ' ≠ ℓ := by
          rintro rfl
          have : (x.pool.lk.erase ℓ').val ℓ' = some (R', .held) := hO
          rw [FMap.val_erase_self] at this
          cases this
        have hO' : x.pool.lk.val ℓ' = some (R', .held) := by
          have : (x.pool.lk.erase ℓ).val ℓ' = some (R', .held) := hO
          rwa [FMap.val_erase_of_ne _ hne] at this
        rcases fwdp_move_lk hmove hl with ⟨e₀, h0⟩ | hm
        · exact hat.cpHeld ℓ' R' hO' hA R'' e₀ h0
        · rw [hmade0] at hm; exact absurd hm (Finset.notMem_empty _)
      thPriv := hat.thPriv
      cpShare := by
        have hfr : ∀ (ℓ' : 𝔸) (R' : Fml) (r' : Part 𝔸 W Fml),
            x₁.pool.lk.val ℓ' = some (R', .free r') → ℓ' ≠ ℓ ∧ x.pool.lk.val ℓ' = some (R', .free r') :=
          fun ℓ' R' r' hO => by
            have hO1 : (x.pool.lk.erase ℓ).val ℓ' = some (R', .free r') := hO
            have hne : ℓ' ≠ ℓ := by
              rintro rfl
              rw [FMap.val_erase_self] at hO1
              cases hO1
            exact ⟨hne, by rwa [FMap.val_erase_of_ne _ hne] at hO1⟩
        refine shA_frame _ hat.cpShare (fun ℓ' R' r' hO hA => ⟨R', r', (hfr ℓ' R' r' hO).2, hA⟩) ?_
        intro ℓ' R' r' hO hA i hi hne hc
        obtain ⟨-, hO'⟩ := hfr ℓ' R' r' hO
        have hil : i ≠ Slot.lock ℓ := by
          rintro rfl
          rw [Cfg.part_lock_of hlk] at hc
          exact h2 ℓ' R' r' (FMap.mem_dom_iff.2 (Option.isSome_iff_exists.1 hc)) hA hO'
        refine ⟨i, ?_, hne, ?_⟩
        · show i ∈ (x.pool.withTbl (x.pool.toTbl.lkDel ℓ)).slots
          rw [Cfg.slots_lkDel]
          exact Finset.mem_erase.2 ⟨hil, hi⟩
        · show (((x.pool.withTbl (x.pool.toTbl.lkDel ℓ)).part
            ((Env.liberal M sem E F).part x.env) i).2.2.1.val ℓ').isSome
          rw [Cfg.part_lkDel, Function.update_of_ne hil]
          exact hc
      loose := Loose.move hmove hz ⟨z', hz'⟩ hat.loose
      knownL := Known.move hat.knownL hmv
      knownR := hat.knownR
      fitL := ⟨z', hz'⟩
      fitR := hat.fitR }

  have e1 : (bdPerm pre • x₁.pool).lk = (bdPerm pre • x.pool).lk.erase ℓ := by
    show bdPerm pre • x.pool.lk.erase ℓ = _
    rw [FMap.smul_erase, hρℓ]
    rfl
  have h0 := hat.tbl.lk ℓ'
  rw [e1]
  by_cases hl : ℓ' = ℓ
  · subst hl
    have e3 : (σl.withTbl (σl.toTbl.lkIns ℓ' ((c₀.setHeld true).fml, LockE.free p))).lk.val ℓ' =
        some ((c₀.setHeld true).fml, LockE.free p) := FMap.val_insert_self _ _ _
    rw [FMap.val_erase_self]
    dsimp only
    rw [ite_eq_right (by simpa using (hpk : ℓ' ∉ x₁.park.2.2.1.dom)), e3, hfml]
    exact hrl
  · rw [FMap.val_erase_of_ne _ hl]
    have e2 : (σl.withTbl (σl.toTbl.lkIns ℓ ((c₀.setHeld true).fml, LockE.free p))).lk.val ℓ' =
        σl.lk.val ℓ' := FMap.val_insert_of_ne _ hl _
    dsimp only at h0 ⊢
    rw [e2]
    exact h0

end

end SSA.V76b54c82.SC.Pool
