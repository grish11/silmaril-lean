module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvNodeOldA.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvNodeOldB.Defs
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdThrDetachA.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdEnvNodeOldB
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.Named.liberal Env.liberal LibSt)
open _root_.SSA.V13afee2b.SC.Pool (ftd_sem_emp ftd_shown_hdl ftd_thrE_part_smul)
open _root_.SSA.V15c66f83.SC.Pool (backTbl_th supports_noFree)
open _root_.SSA.V292a0645.SC.Pool (supports_lzOf)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt LzSt.seen_subset bdPerm tkn tkn_subset_of_join)
open _root_.SSA.V35c1ddb8.SC.Pool (tkn_subset_of_supports)
open _root_.SSA.V6807f849.SC.Pool (sub_of_slot tkn_hdl)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] in
theorem proof_fon_env_frame {X : Type u} {σ : Cfg 𝔸 S W Fml X} {g g' k z : Part 𝔸 W Fml}
    (h : BigJoin (σ.part g) σ.slots z) (hj : Join g' k g) :
    ∃ z', BigJoin (σ.part g') σ.slots z' ∧ Join z' k z := by
  obtain ⟨R, hR, hgR⟩ := Cfg.take_env h
  obtain ⟨z', h1, h2⟩ := join_assoc (join_comm hj) hgR
  exact ⟨z', BigJoin.of_take Cfg.env_mem_slots (Cfg.env_others hR) h1, join_comm h2⟩

theorem proof_fonDetach (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FonLblOk fonIsDetach M sem E own G Rs F τz d Jr := by
  intro H θ pre gh x D σr σr' q q' B N lab z Dl σl acc hP hat hfit hm hq _hlb _hacc hMv
    hF hB _hck _hgv hne _hfr
  obtain ⟨θ', hθ'⟩ : ∃ θ' : FinPerm 𝔸, θ' = θ := ⟨_, rfl⟩
  have hag : ∀ a ∈ D, θ a ∈ Dl → θ' a = θ a := fun _ _ _ => by rw [hθ']
  rw [← hθ']
  cases lab with
  | fork _ _ => exact hP.elim
  | stop _ _ => exact hP.elim
  | join _ _ => exact hP.elim
  | newlock _ _ _ => exact hP.elim
  | acquire _ _ => exact hP.elim
  | release _ _ => exact hP.elim
  | destroy _ _ => exact hP.elim
  | detach a =>
  have hW := H.back.w1
  have hsem := H.back.semEq
  have hNE := H.back.named
  have libN : (Env.liberal M sem E F).Named G :=
    Env.Named.liberal hW H.back.pers H.back.equiv H.back.noInv hsem hNE H.fEq
  obtain ⟨ρ, g, o⟩ := q
  obtain ⟨ρ', g', o'⟩ := q'
  simp only at hq
  subst ρ'
  simp only at hMv hF hne hfit ⊢
  cases hm with
  | env _ _ hok hprod =>
  obtain ⟨T₀, T₀', hE₀⟩ := hok
  cases hE₀ with
  | node _ hT₀ =>
  cases hT₀ with
  | detach _ Q₀ e₀ hj₀ _ _ _ =>
  cases hMv with
  | node hEA _ =>
  cases hEA with
  | node _ hT =>
  cases hT with
  | detach _ Q e hj hsemQ hth hpart =>

  rcases hat.phase with ⟨hp0, -⟩ | ⟨-, hσo, hI⟩
  · exact absurd hp0 hne

  have hgL : Sub ((Env.liberal M sem E F).part o) g :=
    sub_of_slot (f := ρ.part ((Env.liberal M sem E F).part o)) (i := Slot.env) hat.prodR
      Cfg.env_mem_slots
  have hQ : Q₀ = Q := by
    have h1 := hdl_sub (Sub.trans ⟨_, hj₀⟩ hgL)
    have h2 := hdl_sub ⟨_, hj⟩
    rw [h1] at h2
    cases h2
    rfl
  subst hQ

  obtain ⟨s, hsD, hsσ, hsq, hsθ⟩ := hat.names
  have hso : Supports (↑s : Set 𝔸) o :=
    fun π hπ => congrArg (fun q : (Env.goOn M sem E F d).Q => q.2.2) (hsq π hπ)
  have hGD : G ⊆ D := hat.gKnown
  have hxS : Supports (↑Dl : Set 𝔸) x := supports_lzOf
    (Q := LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) hat.knownL.state
  have hGDl : G ⊆ Dl := hI.seenG.trans (LzSt.seen_subset (supports_noFree hxS))
  have hsA : ∀ b ∈ s, θ' b = θ b := fun b hb => hag b (hsD hb) (hsθ b hb)
  have hθ'G : ∀ b ∈ G, θ' b = b := fun b hb =>
    (hag b (hGD hb) (by rw [hat.fixG b hb]; exact hGDl hb)).trans (hat.fixG b hb)
  have hθ's : ∀ b ∈ (↑s : Set 𝔸), θ' b = θ b := fun b hb => hsA b hb
  have hθ'σ : θ' • σr = θ • σr := hsσ.smul_eq_of_eqOn hθ's
  have hxo : θ' • o = x.env := (hso.smul_eq_of_eqOn hθ's).trans hat.env.symm
  have hpart' : ∀ q : (Env.liberal M sem E F).Q,
      (Env.liberal M sem E F).part (θ' • q) = θ' • (Env.liberal M sem E F).part q :=
    libN.part θ' hθ'G
  have has : a ∈ s := FMap.dom_subset_of_supports
    (Tbl.supports_iff.1 (Cfg.supports_tbl hsσ)).2 (FMap.mem_dom_of_eq_some hth)
  have hθa : θ' a = θ a := hsA a has

  have hthθ' : (θ' • σr.toTbl).th.val (θ' a) = some (θ' • (Q₀, e)) :=
    FMap.smul_val_of_some θ' hth
  have hthθ : (θ • σr.toTbl).th.val (θ' a) = some (θ' • (Q₀, e)) := by
    rw [← Cfg.smul_toTbl, ← hθ'σ]; exact hthθ'

  set gLx : Part 𝔸 W Fml := (Env.liberal M sem E F).part x.env with hgLx
  set gLx' : Part 𝔸 W Fml := (Env.liberal M sem E F).part (θ' • o') with hgLx'
  have hjx : Join gLx' (hdl W (θ' a) (θ' • Q₀)) gLx := by
    have h := NomSepAlg.join_smul θ' hj₀
    rw [smul_hdl] at h
    rw [hgLx, hgLx', ← hxo, hpart', hpart']
    exact h
  obtain ⟨p', hprodL, hjp⟩ := proof_fon_env_frame hI.prodOk hjx
  have hmem : θ' a ∈ tkn x.prod := tkn_subset_of_join (join_comm hjp) (by rw [tkn_hdl]; simp)
  have hmemL : θ' a ∈ tkn gLx := tkn_subset_of_join (join_comm hjx) (by rw [tkn_hdl]; simp)
  have hnp : θ' a ∉ x.priv := fun h => Finset.disjoint_left.1 hat.privTk hmemL h
  set bd : FinPerm 𝔸 := bdPerm pre with hbd
  have hbda : bd (θ' a) = θ' a :=
    hat.proph.fix (tkn_subset_of_supports hI.seenProd hmem)
      (Finset.disjoint_left.1 hI.tkWait hmem)
  have hA : θ' a ∉ (bd • x.pool).th.dom := by
    intro h
    rw [Cfg.smul_toTbl, Tbl.smul_th, FMap.smul_dom, FinPerm.mem_map] at h
    have h1 := hat.thPriv h
    have h2 : bd (bd⁻¹ (θ' a)) = bd⁻¹ (θ' a) :=
      hat.proph.fix (hI.seenPriv h1) (Finset.disjoint_left.1 hI.privWait h1)
    rw [FinPerm.apply_inv_self] at h2
    exact hnp (h2 ▸ h1)

  have hT : (θ • σr.toTbl).th.val (θ' a) = _ := hat.tbl.th (θ' a)
  rw [hthθ, ite_eq_right hA] at hT
  by_cases hpk : θ' a ∈ (∅ : Finset 𝔸) ∨ θ' a ∈ x.park.2.1.dom
  · rw [ite_eq_left hpk] at hT
    cases hT
  rw [ite_eq_right hpk] at hT
  have hσl : σl.toTbl.th.val (θ' a) = some (θ' • Q₀, θ' • e) := hT.symm

  obtain ⟨zl, hzl⟩ := hat.fitL
  have hshj : Join (shown ({ x with prod := p' })) (hdl W (θ' a) (θ' • Q₀)) (shown x) :=
    ftd_shown_hdl hjp hnp
  have hpθ : (θ' • e).part = emp := by
    rw [ftd_thrE_part_smul, hpart, NomSepAlg.smul_emp (𝔸 := 𝔸)]
  have hTL : TAct sem σl.toTbl (shown x) (.detach (θ' a)) (σl.toTbl.thDel (θ' a))
      (shown ({ x with prod := p' })) :=
    TAct.detach (θ' a) (θ' • Q₀) (θ' • e) hshj (ftd_sem_emp hsem hsemQ θ') hσl hpθ
  have hMl : Move sem σl (shown x) (θ' • (MvLbl.node (.detach a) : MvLbl 𝔸 W Fml Z))
      (σl.withTbl (σl.toTbl.thDel (θ' a))) (shown ({ x with prod := p' })) :=
    Move.node (EAct.node trivial hTL) (Finset.disjoint_empty_left _)
  have hFl' : Fits sem (σl.withTbl (σl.toTbl.thDel (θ' a))) (shown ({ x with prod := p' })) :=
    TAct.fitsAt_env hTL trivial hzl

  have htbl := backTbl_th hat.tbl (θ' a) ⟨hA, hpk⟩
    (σ' := σl.withTbl (σl.toTbl.thDel (θ' a)))
    (τ' := (θ' • ρ).withTbl (θ' • σr.withTbl (σr.toTbl.thDel a)).toTbl) rfl
    (by
      show θ' • σr.lk = (θ • σr).lk
      rw [← hθ'σ]; rfl)
    (fun b hb => FMap.val_erase_of_ne _ hb)
    (fun b hb => by
      show (θ' • σr.th.erase a).val b = (θ • σr.th).val b
      rw [show θ • σr.th = (θ • σr).th from rfl, ← hθ'σ]
      show (θ' • σr.th.erase a).val b = (θ' • σr.th).val b
      rw [FMap.smul_val, FMap.smul_val, FMap.val_erase_of_ne]
      intro h
      apply hb
      rw [← h, FinPerm.apply_inv_self])
    (by
      show (θ' • σr.th.erase a).val (θ' a) = (σl.th.erase (θ' a)).val (θ' a)
      rw [FMap.smul_val_apply, FMap.val_erase_self, FMap.val_erase_self]
      rfl)

  have hslot : ∀ i ∈ (σl.withTbl (σl.toTbl.thDel (θ' a))).slots,
      i ∈ σl.slots ∧ tkn ((σl.withTbl (σl.toTbl.thDel (θ' a))).part
        (shown ({ x with prod := p' })) i) ⊆ tkn (σl.part (shown x) i) := by
    intro i hi
    rw [Cfg.slots_thDel] at hi
    obtain ⟨hne', hi'⟩ := Finset.mem_erase.1 hi
    refine ⟨hi', ?_⟩
    rw [Cfg.part_thDel, Function.update_of_ne hne']
    by_cases hie : i = .env
    · subst hie
      exact tkn_subset_of_join hshj
    · rw [Cfg.part_env σl (shown x), Function.update_of_ne hie]
  refine ⟨⟨by delta MvLbl.given; delta Lbl.given; simp, ?_⟩, fun _ => ⟨p', σl.toTbl.thDel (θ' a), ?_, hMl, hFl',
    ⟨htbl.lk, htbl.th⟩, ?_⟩⟩
  · show Disjoint {θ' a} x.wait
    exact Finset.disjoint_singleton_left.2 (Finset.disjoint_left.1 hI.tkWait hmem)
  · exact hprodL
  · exact
      { tkFree := hat.tkFree.mono_left (tkn_subset_of_join hjp)
        slotFree := fun i hi => (hat.slotFree i (hslot i hi).1).mono_left (hslot i hi).2
        slotPriv := fun i hi => (hat.slotPriv i (hslot i hi).1).mono_left (hslot i hi).2
        privLk := fun n φ e h => hat.privLk n φ e h
        privTh := fun n φ e' h => by
          have hn : n ≠ θ' a := fun hn => by
            subst hn
            have : (σl.th.erase (θ' a)).val (θ' a) = none := FMap.val_erase_self _ _
            rw [show (σl.withTbl (σl.toTbl.thDel (θ' a))).th = σl.th.erase (θ' a) from rfl,
              this] at h
            cases h
          have h' : σl.th.val n = some (φ, e') := by
            rw [← FMap.val_erase_of_ne _ hn]; exact h
          exact hat.privTh n φ e' h'
        cpHeld := fun ℓ R h1 h2 R' e' h3 => hat.cpHeld ℓ R h1 h2 R' e' h3
        privTk := hat.privTk.mono_left (tkn_subset_of_join hjx)
        keyTbl := by
          have hk := hat.keyFree
          simp only [Finset.disjoint_union_left] at hk
          refine Finset.disjoint_union_left.2 ⟨hk.1.1.1.1.2, ?_⟩
          refine hk.1.1.1.2.mono_left ?_
          show (σl.th.erase (θ' a)).dom ⊆ σl.th.dom
          rw [FMap.dom_erase]
          exact Finset.erase_subset _ _
        stop := fun _ _ h => by cases h }

end

end SSA.V76b54c82.SC.Pool
