module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvNodeOldTA.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvNodeOldTB.Defs
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdThrJoinD.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdEnvNodeOldTB
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt)
open _root_.SSA.V0ec8184a.SC.Pool (lib_part_smul)
open _root_.SSA.V13afee2b.SC.Pool (ftd_shown_hdl)
open _root_.SSA.V15c66f83.SC.Pool (backTbl_th)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt bdPerm tkn tkn_subset_of_join)
open _root_.SSA.V35c1ddb8.SC.Pool (tkn_subset_of_supports)
open _root_.SSA.V6807f849.SC.Pool (sub_of_slot tkn_hdl tkn_join)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] in
theorem proof_fot_slot_tkn_thdel {X : Type u} {σ : Cfg 𝔸 S W Fml X} {n : 𝔸}
    {e : Fml × ThrE (Part 𝔸 W Fml)} {g g' : Part 𝔸 W Fml} (hn : σ.th.val n = some e)
    (hg : tkn g' ⊆ tkn g ∪ tkn e.2.part) :
    ∀ i ∈ (σ.withTbl (σ.toTbl.thDel n)).slots, i ∈ σ.slots ∧
      tkn ((σ.withTbl (σ.toTbl.thDel n)).part g' i) ⊆
        tkn (σ.part g i) ∪ tkn (σ.part g .env) ∪ tkn (σ.part g (.ent n)) := by
  intro i hi
  rw [Cfg.slots_thDel] at hi
  obtain ⟨hil, hi'⟩ := Finset.mem_erase.1 hi
  refine ⟨hi', ?_⟩
  rw [Cfg.part_thDel, Cfg.part_env σ g g', Function.update_of_ne hil]
  have hpl : σ.part g (.ent n) = e.2.part := Cfg.part_ent_of hn
  by_cases hie : i = .env
  · subst hie
    rw [Function.update_self, hpl]
    intro a ha
    rcases Finset.mem_union.1 (hg ha) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by rw [Cfg.part_env σ g g]; simpa using h))
    · exact Finset.mem_union_right _ h
  · rw [Function.update_of_ne hie]
    exact Finset.subset_union_left.trans Finset.subset_union_left

theorem proof_fotJoin (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FonLblOk fotIsJoin M sem E own G Rs F τz d Jr := by
  intro H θ pre gh x D σr σr' q q' B N lab z Dl σl acc hP hat _hfit hm hq _hlb _hacc hMv _hF _hB
    _hck _hgv hne _hfr
  cases lab with
  | fork _ _ => exact hP.elim
  | stop _ _ => exact hP.elim
  | destroy _ _ => exact hP.elim
  | newlock _ _ _ => exact hP.elim
  | detach _ => exact hP.elim
  | release _ _ => exact hP.elim
  | acquire _ _ => exact hP.elim
  | join a pq =>
  obtain ⟨ρ, g, o⟩ := q
  obtain ⟨ρ', g', o'⟩ := q'
  simp only at hq
  subst ρ'
  simp only at hMv hne ⊢
  cases hm with
  | env _ _ hok _hprod =>
  obtain ⟨T₀, T₀', hE₀⟩ := hok
  cases hE₀ with
  | node _ hT₀ =>
  cases hT₀ with
  | join _ Q _ hj _hth hj' =>
  rename_i p₀
  cases hMv with
  | node hEA _ =>
  cases hEA with
  | node _ hT =>
  cases hT with
  | join _ Q₁ _ hjR hthR _hjR' =>
  set σr' : Cfg 𝔸 S W Fml Zr := σr.withTbl (σr.toTbl.thDel a) with hσr'd
  obtain ⟨-, hI⟩ := hat.ftb_inv hne

  have hgL : Sub ((Env.liberal M sem E F).part o) g :=
    sub_of_slot (f := ρ.part ((Env.liberal M sem E F).part o)) (i := Slot.env) hat.prodR
      Cfg.env_mem_slots
  have hQ : Q = Q₁ := by
    have e0 := hdl_sub ((Sub.of_join_right hj).trans hgL)
    have e1 := hdl_sub (Sub.of_join_right hjR)
    exact congrArg Excl.val (Option.some.inj (e0.symm.trans e1))
  subst hQ
  set n : 𝔸 := θ a with hn
  set bd : FinPerm 𝔸 := bdPerm pre with hbd
  set gLx : Part 𝔸 W Fml := (Env.liberal M sem E F).part x.env with hgLx
  set gLx' : Part 𝔸 W Fml := (Env.liberal M sem E F).part (θ • o') with hgLx'
  have hxo : θ • o = x.env := hat.env.symm
  have hpart : ∀ q : (Env.liberal M sem E F).Q,
      (Env.liberal M sem E F).part (θ • q) = θ • (Env.liberal M sem E F).part q :=
    fun q => lib_part_smul θ q
  have hjl : Join (θ • p₀) (hdl W n (θ • Q)) gLx := by
    have h := NomSepAlg.join_smul θ hj; rw [smul_hdl] at h
    rw [hgLx, ← hxo, hpart]; exact h
  have hj'l : Join (θ • p₀) (θ • pq) gLx' := by
    have h := NomSepAlg.join_smul θ hj'
    rw [hgLx', hpart]; exact h

  obtain ⟨Fr, hFr, hjFr⟩ := Cfg.take_env hI.prodOk
  have hjFr' : Join gLx Fr x.prod := hjFr
  have hmemL : n ∈ tkn gLx := tkn_subset_of_join (join_comm hjl) (by rw [tkn_hdl]; simp)
  have hmem : n ∈ tkn x.prod := tkn_subset_of_join hjFr' hmemL
  have hnp : n ∉ x.priv := fun h => Finset.disjoint_left.1 hat.privTk hmemL h
  have hbdn : bd n = n :=
    hat.proph.fix (tkn_subset_of_supports hI.seenProd hmem)
      (Finset.disjoint_left.1 hI.tkWait hmem)

  have hA : n ∉ (bd • x.pool).th.dom := by
    intro h
    rw [Cfg.smul_toTbl, Tbl.smul_th, FMap.smul_dom, FinPerm.mem_map] at h
    rw [FinPerm.inv_apply_of_fixes hbdn] at h
    exact hnp (hat.thPriv h)

  have hθth : (θ • σr).th.val n = some (θ • (Q, ThrE.stopped pq)) := FMap.smul_val_of_some θ hthR
  have hpk : n ∉ x.park.2.1.dom := by
    intro h
    have hT := hat.tbl.th n
    have hT' : (θ • σr).th.val n = _ := hT
    rw [hθth, ite_eq_right hA, ite_eq_left (Or.inr h)] at hT'
    cases hT'
  have hσl : σl.th.val n = some (θ • Q, ThrE.stopped (θ • pq)) := by
    have hT := hat.tbl.th n
    have hT' : (θ • σr).th.val n = _ := hT
    rw [hθth, ite_eq_right hA, ite_eq_right (by rintro (h | h); exacts [Finset.notMem_empty _ h, hpk h])] at hT'
    exact hT'.symm

  obtain ⟨z', hz'1, hz'⟩ := join_xchg hjl hjFr'
  have hshj : Join (shown ({ x with prod := z' } : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)))
      (hdl W n (θ • Q)) (shown x) := ftd_shown_hdl hz' hnp
  obtain ⟨zl, hFl⟩ := hat.fitL
  have hent : Slot.ent n ∈ σl.slots := Cfg.ent_mem_slots.2 (FMap.mem_dom_of_eq_some hσl)
  obtain ⟨e₁, E₁, -, hjE, -, hiE⟩ := BigJoin.take2 Cfg.env_mem_slots hent
    (fun h => by cases h) hFl.prod
  have hpe : σl.part (shown x) (Slot.ent n) = θ • pq := by
    rw [Cfg.part_ent_of hσl]; rfl
  rw [hpe] at hjE
  obtain ⟨w, hw, -⟩ := join_assoc' hiE hjE
  obtain ⟨w₀, hw₀, -⟩ := join_xchg hshj hw
  have hpqP : Disjoint (tkn (θ • pq)) x.priv := by
    have h := hat.slotPriv _ hent
    rwa [hpe] at h
  have hpqF : Disjoint (tkn (θ • pq)) x.env.free := by
    have h := hat.slotFree _ hent
    rwa [hpe] at h
  obtain ⟨xg, hxgj, hxgsh⟩ := ftj2_shown_unjoin hw₀ hpqP
    (Finset.disjoint_left.2 fun ℓ hℓ hP => (Finset.mem_sdiff.1 (Finset.mem_filter.1 hℓ).1).2 hP)
    (fun ℓ hℓ => by
      obtain ⟨hℓd, hℓf⟩ := Finset.mem_filter.1 hℓ
      obtain ⟨hℓd, hℓp⟩ := Finset.mem_sdiff.1 hℓd
      obtain ⟨⟨R₁, e₂⟩, he₂⟩ := FMap.mem_dom_iff.1 hℓd
      rw [he₂] at hℓf
      cases e₂ with
      | held => cases hℓf
      | free r =>
        obtain ⟨cl, hcl, hclh⟩ := hI.cpFree ℓ R₁ r he₂ hℓp
        refine ⟨cl, ?_, hclh⟩
        have := FMap.join_val_right_none hz'.2.2.1 (a := ℓ) rfl
        rw [← this]
        exact hcl)

  obtain ⟨v, hv1, hv2⟩ := join_xchg hz'1 hxgj
  obtain rfl := join_func hj'l hv1
  have hprodL : BigJoin (x.pool.part gLx') x.pool.slots xg :=
    BigJoin.of_take Cfg.env_mem_slots (Cfg.env_others hFr) hv2

  have hshown' : (shown ({ x with prod := xg } : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))) = w₀ :=
    hxgsh
  have hTL : TAct sem σl.toTbl (shown x) (.join n (θ • pq)) (σl.toTbl.thDel n) w₀ :=
    TAct.join n (θ • Q) (θ • pq) hshj hσl hw₀
  have hlbl : (θ • (MvLbl.node (.join a pq) : MvLbl 𝔸 W Fml Z)) =
      MvLbl.node (.join n (θ • pq)) := rfl
  set σl' : Cfg 𝔸 S W Fml Z := σl.withTbl (σl.toTbl.thDel n) with hσl'
  have hMl : Move sem σl (shown x) (θ • (MvLbl.node (.join a pq) : MvLbl 𝔸 W Fml Z)) σl'
      (shown ({ x with prod := xg } : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))) := by
    rw [hshown', hlbl]
    exact Move.node (EAct.node trivial hTL) (Finset.disjoint_empty_left _)
  have hFl' : Fits sem σl'
      (shown ({ x with prod := xg } : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))) := by
    rw [hshown']
    exact TAct.fitsAt_env hTL trivial hFl

  have hrsupp : ∀ {s₁ : Finset 𝔸}, Supports (↑s₁ : Set 𝔸) σl → supp (θ • pq) ⊆ s₁ := by
    intro s₁ hs₁
    have hσth := (Tbl.supports_iff.1 (Cfg.supports_tbl hs₁)).2
    refine supp_subset fun π hπ => ?_
    have h1 := congrArg Prod.snd (FMap.supports_val hσth hσl π hπ)
    change ThrE.stopped (π • θ • pq) = ThrE.stopped (θ • pq) at h1
    exact ThrE.stopped.inj h1
  have hw0 : Disjoint (MvLbl.node (.join n (θ • pq)) : MvLbl 𝔸 W Fml Z).names x.wait := by
    obtain ⟨sc, hsc, hscw⟩ := hI.conf
    have hd : Disjoint sc x.wait := (Finset.disjoint_union_right.1 hscw).1
    show Disjoint ({n} ∪ supp (θ • pq)) x.wait
    exact Finset.disjoint_union_left.2 ⟨Finset.disjoint_singleton_left.2
      (Finset.disjoint_left.1 hI.tkWait hmem), hd.mono_left (hrsupp hsc)⟩
  refine ⟨⟨by rw [hlbl]; exact hrsupp hat.knownL.pool, by rw [hlbl]; exact hw0⟩, fun _ =>
    ⟨xg, σl.toTbl.thDel n, hprodL, hMl, hFl', ?_, ?_⟩⟩
  ·
    have htbl := backTbl_th hat.tbl n ⟨hA, by
        rintro (h | h); exacts [Finset.notMem_empty _ h, hpk h]⟩
      (σ' := σl')
      (τ' := (θ • ρ).withTbl (θ • σr').toTbl) rfl rfl
      (fun b hb => FMap.val_erase_of_ne _ hb)
      (fun b hb => by
        show (θ • σr.th.erase a).val b = (θ • σr.th).val b
        rw [FMap.smul_val, FMap.smul_val, FMap.val_erase_of_ne]
        intro h
        apply hb
        rw [hn, ← h, FinPerm.apply_inv_self])
      (by
        show (θ • σr.th.erase a).val (θ a) = (σl.th.erase (θ a)).val (θ a)
        rw [FMap.smul_val_apply, FMap.val_erase_self, FMap.val_erase_self]
        rfl)
    exact ⟨htbl.lk, htbl.th⟩
  ·
    have hwt : tkn w₀ ⊆ tkn (shown x) ∪ tkn (θ • pq) := by
      rw [tkn_join hw₀]
      intro b hb
      rcases Finset.mem_union.1 hb with hb | hb
      · exact Finset.mem_union_left _ (tkn_subset_of_join hshj hb)
      · exact Finset.mem_union_right _ hb
    have hslot := proof_fot_slot_tkn_thdel (σ := σl) (g := (shown x)) (g' := w₀) hσl hwt
    have hshF : Disjoint (tkn (shown x)) x.env.free := hat.slotFree .env Cfg.env_mem_slots
    have hshP : Disjoint (tkn (shown x)) x.priv := hat.slotPriv .env Cfg.env_mem_slots
    have hgt : tkn gLx' ⊆ tkn gLx ∪ tkn (θ • pq) := by
      rw [tkn_join hj'l]
      intro b hb
      rcases Finset.mem_union.1 hb with hb | hb
      · exact Finset.mem_union_left _ (tkn_subset_of_join hjl hb)
      · exact Finset.mem_union_right _ hb
    have hxgt : tkn xg ⊆ tkn x.prod ∪ tkn (θ • pq) := by
      rw [tkn_join hxgj]
      intro b hb
      rcases Finset.mem_union.1 hb with hb | hb
      · exact Finset.mem_union_left _ (tkn_subset_of_join hz' hb)
      · exact Finset.mem_union_right _ hb
    have hthv : ∀ m φ e, σl'.th.val m = some (φ, e) → σl.th.val m = some (φ, e) := by
      intro m φ e h
      by_cases hm : m = n
      · subst hm
        have h' : σl'.th.val (θ a) = none := FMap.val_erase_self _ _
        rw [h'] at h
        cases h
      · rw [← FMap.val_erase_of_ne _ hm]; exact h
    exact
      { tkFree := Finset.disjoint_of_subset_left hxgt
          (Finset.disjoint_union_left.2 ⟨hat.tkFree, hpqF⟩)
        slotFree := fun i hi => by
          obtain ⟨hi', hsub⟩ := hslot i hi
          rw [hshown']
          refine Finset.disjoint_of_subset_left hsub (Finset.disjoint_union_left.2
            ⟨Finset.disjoint_union_left.2 ⟨hat.slotFree i hi', hshF⟩, by rw [hpe]; exact hpqF⟩)
        slotPriv := fun i hi => by
          obtain ⟨hi', hsub⟩ := hslot i hi
          rw [hshown']
          refine Finset.disjoint_of_subset_left hsub (Finset.disjoint_union_left.2
            ⟨Finset.disjoint_union_left.2 ⟨hat.slotPriv i hi', hshP⟩, by rw [hpe]; exact hpqP⟩)
        privLk := fun m φ e h => hat.privLk m φ e h
        privTh := fun m φ e h => hat.privTh m φ e (hthv m φ e h)
        cpHeld := fun ℓ₀ R₀ h1 h2 R₁ e h3 => hat.cpHeld ℓ₀ R₀ h1 h2 R₁ e h3
        privTk := Finset.disjoint_of_subset_left hgt
          (Finset.disjoint_union_left.2 ⟨hat.privTk, hpqP⟩)
        keyTbl := by
          have hk := hat.keyFree
          simp only [Finset.disjoint_union_left] at hk
          have hd : σl'.th.dom ⊆ σl.th.dom := by
            show (σl.th.erase n).dom ⊆ _
            rw [FMap.dom_erase]
            exact Finset.erase_subset _ _
          show Disjoint (σl.lk.dom ∪ σl'.th.dom) _
          exact Finset.disjoint_union_left.2 ⟨hk.1.1.1.1.2, hk.1.1.1.2.mono_left hd⟩
        stop := fun _ _ h => by cases h }

end

end SSA.V76b54c82.SC.Pool
