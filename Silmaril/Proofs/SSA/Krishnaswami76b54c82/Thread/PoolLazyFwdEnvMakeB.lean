module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvMakeA.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyPreKeep.Thms
import all Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolLazyPreKeep

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdEnvMakeB
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt LibSt.supports_iff stripTok stripTok_smul)
open _root_.SSA.V292a0645.SC.Pool (supports_lzOf)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt LzSt.seen_subset LzSt.start LzSt.supports_iff tkn)
open _root_.SSA.V6807f849.SC.Pool (tkn_subset_supp)
open _root_.SSA.Vc314fd3e.SC.Pool (LibSt.noFree)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}

theorem proof_fmk_known_noFree {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {g : Part 𝔸 W Fml}
    {o : LibSt 𝔸 S W Fml Y E.Q} {sn : Finset 𝔸}
    (h : Known (Env.lazyOf M sem E G Rs F) D σ (Sum.inl (LzSt.start S Y g o sn))) :
    Known (Env.lazyOf M sem E G Rs F) D σ (Sum.inl (LzSt.start S Y g (LibSt.noFree o) sn)) := by
  refine ⟨h.env, h.pool, ?_⟩
  have h1 := supports_lzOf (Q := LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) h.state
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := LzSt.supports_iff.1 h1
  have a3' : Supports (↑D : Set 𝔸) (LibSt.noFree o) := fmk_supports_noFree a3
  have h2 : Supports (↑D : Set 𝔸) (LzSt.start S Y g (LibSt.noFree o) sn : LzSt 𝔸 S W Fml Y
      (LibSt 𝔸 S W Fml Y E.Q)) :=
    LzSt.supports_iff.2 ⟨a1, a2, a3', a4, a5, a6, a7, a8⟩
  intro π hπ
  exact congrArg Sum.inl (h2 π hπ)

theorem PreStart.proof_make (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent) (hM : ∀ a, M.PersAct a)
    (hN : E.Named G)
    {D : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml Z} {g g' z : Part 𝔸 W Fml}
    {o o' : LibSt 𝔸 S W Fml Y E.Q} {sn B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z}
    {l₀ : MvLbl 𝔸 W Fml Y} {acc : Bool}
    (hP : PreStart M sem E G Rs F D σ g (LibSt.noFree o) sn)
    (hsn : Supports (↑sn : Set 𝔸) o)
    (hlf : ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) o.pool ∧ Supports (↑s : Set 𝔸) o.env ∧
      Disjoint s o.free)
    (hGf : Disjoint G o.free)
    (hkf : Disjoint (σ.pool.dom ∪ σ.tok.dom ∪ σ.out.dom) o.free) (hzF : Disjoint (tkn z) o.free)
    (hF : FitsAt sem σ g z) (hmv : Move sem σ g l σ' g') (hfit : Fits sem σ' g')
    (hd : Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1)) (hrel : LRel NoRes l l₀)
    (hprodg : BigJoin ((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y).part
        ((Env.liberal M sem E F).part o'))
      (⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y).slots g')
    (hlib : (Env.liberal M sem E F).move o B N l₀ acc o') (hgv : Disjoint l.given o.free)
    (hK' : Known (Env.lazyOf M sem E G Rs F) (D ∪ N ∪ supp (𝔸 := 𝔸) z.1) σ'
      (Sum.inl (LzSt.start S Y g' o' (sn ∪ B ∪ l.names)))) :
    PreStart M sem E G Rs F (D ∪ N ∪ supp (𝔸 := 𝔸) z.1) σ' g' (LibSt.noFree o') (sn ∪ B ∪ l.names) := by
  have hfs : o.free ⊆ sn := (LibSt.supports_iff.1 hsn).2.2.2.1
  have hps : o.priv ⊆ sn := (LibSt.supports_iff.1 hsn).2.2.2.2
  have hsD : sn ⊆ D := hP.seen.1
  obtain ⟨hσD, -, hσkD, -⟩ := pk_cfg_doms hP.known.pool
  obtain ⟨s₀, hs₀σ, -⟩ := hP.conf
  obtain ⟨s₁, hs₁p, hs₁e, hs₁f⟩ := hlf
  have hBD : Disjoint B D := hd.mono_right Finset.subset_union_left
  have hBf : Disjoint B o.free := hBD.mono_right (hfs.trans hsD)
  obtain ⟨hgeq, hneq⟩ := hrel.names_noRes
  have hgv' : Disjoint l₀.given o.free := by rw [← hgeq]; exact hgv
  obtain ⟨hff, -, -, hpool', hdoms', hpriv', hqp, hmade, hold', hprod',
    hsup⟩ := pk_lib_move hW hI hM hN hP.seen.2.1 hsn hs₁p hs₁e hs₁f hGf
      hP.libProd hP.libOld hBf hgv' hlib
  have hg' : g' = stripTok o'.priv o'.prod := pk_bigJoin_empty hprodg
  have hσpool : σ'.pool = σ.pool := hmv.pool_eq

  have hσn : ∀ a, a ∈ σ.pool.dom ∪ σ.tok.dom → a ∉ B ∧ a ∉ o.free := by
    intro a ha
    refine ⟨fun hB => ?_, fun hf => Finset.disjoint_left.1 hkf (Finset.mem_union_left _ ha) hf⟩
    rcases Finset.mem_union.1 ha with ha | ha
    · exact Finset.disjoint_left.1 hBD hB (hσD ha)
    · exact Finset.disjoint_left.1 hBD hB (hσkD ha)
  have hsn's : sn ∪ B ∪ l₀.given ⊆ sn ∪ B ∪ l.names := by
    rw [hneq]
    exact Finset.union_subset_union subset_rfl (MvLbl.given_subset_names l₀)
  have hsupo : Supports (↑(sn ∪ B ∪ l.names) : Set 𝔸) o' :=
    hsup.mono (Finset.coe_subset.2 hsn's)
  obtain ⟨-, hprs, -, -, hpvs⟩ := LibSt.supports_iff.1 hsupo
  have hsnsn' : sn ⊆ sn ∪ B ∪ l.names := Finset.subset_union_left.trans Finset.subset_union_left
  have hK0 := proof_fmk_known_noFree hK'
  refine
    { known := hK0
      seen := ⟨LzSt.seen_subset (supports_lzOf (Q := LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
          hK0.state), hP.seen.2.1.trans hsnsn', fmk_supports_noFree hsupo, ?_⟩
      libProd := hprod'
      conf := ⟨s₀ ∪ l.names, hmv.supports (hs₀σ.mono (Finset.coe_subset.2
          Finset.subset_union_left)) Finset.subset_union_right, Finset.disjoint_empty_right _⟩
      libConf := ⟨sn ∪ B ∪ l.names, fun π hπ => congrArg LibSt.pool (hsupo π hπ),
          fun π hπ => congrArg LibSt.env (hsupo π hπ), Finset.disjoint_empty_right _⟩
      outThr := by obtain ⟨z', hz'⟩ := hfit; exact hz'.out.symm
      libThr := ?_
      libTok := ?_
      libPrivThr := ?_
      libOld := hold'
      tkFree := Finset.disjoint_empty_right _
      gFree := Finset.disjoint_empty_right _
      oldTok := ?_
      apart := ?_ }
  ·
    rw [hg']
    intro π hπ
    rw [stripTok_smul, hprs π hπ, FinPerm.map_eq_of_fixes fun a ha => hπ a (hpvs ha)]
  · show Disjoint o'.pool.pool.dom σ'.pool.dom
    rw [hσpool]
    refine Finset.disjoint_left.2 fun a ha ha' => ?_
    obtain ⟨haB, haf⟩ := hσn a (Finset.mem_union_left _ ha')
    have hx := hpool' ha
    simp only [Finset.mem_union] at hx
    rcases hx with (h1 | h1) | h1
    · exact Finset.disjoint_left.1 hP.libThr h1 ha'
    · exact haB h1
    · exact haf h1
  · show Disjoint σ'.tok.dom (o'.pool.pool.dom ∪ o'.pool.out.dom)
    have htok : σ'.tok.dom ⊆ σ.tok.dom := by
      cases hmv with
      | quiet _ => exact Finset.Subset.refl _
      | node _ _ => exact Finset.Subset.refl _
      | cont _ _ _ => exact (LRel.not_cont hrel).elim
    refine Finset.disjoint_left.2 fun a ha ha' => ?_
    obtain ⟨haB, haf⟩ := hσn a (Finset.mem_union_right _ (htok ha))
    have hx := hdoms' ha'
    simp only [Finset.mem_union] at hx
    rcases hx with ((h1 | h1) | h1) | h1
    · exact Finset.disjoint_left.1 hP.libTok (htok ha) (Finset.mem_union_left _ h1)
    · exact Finset.disjoint_left.1 hP.libTok (htok ha) (Finset.mem_union_right _ h1)
    · exact haB h1
    · exact haf h1
  · show Disjoint o'.priv σ'.pool.dom
    rw [hσpool]
    refine Finset.disjoint_left.2 fun a ha ha' => ?_
    obtain ⟨haB, haf⟩ := hσn a (Finset.mem_union_left _ ha')
    have hx := hpriv' ha
    simp only [Finset.mem_union] at hx
    rcases hx with (h1 | h1) | h1
    · exact Finset.disjoint_left.1 hP.libPrivThr h1 ha'
    · exact haB h1
    · exact haf h1
  ·
    show ∀ z₁ : Part 𝔸 W Fml, FitsAt sem σ' g' z₁ → Disjoint (tkn z₁) o'.priv
    intro z₁ hz₁
    have hDg : Supports (↑D : Set 𝔸) g :=
      (LzSt.supports_iff.1 (supports_lzOf (Q := LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
        hP.known.state)).2.1
    have hzD : tkn z ⊆ D := (tkn_subset_supp z).trans
      (supports_iff_supp.1 (Cfg.supports_prod hP.known.pool hDg hF.prod))
    have hold := hP.oldTok z hF
    have hr := Move.whole_runs hmv hF hz₁.prod
    rw [pk_tkn_fits hz₁]
    cases hrel with
    | quiet =>
      cases hmv with
      | quiet _ =>
        simp only at hr
        rw [hr, ← pk_tkn_fits hF]
        refine Finset.disjoint_left.2 fun a ha hap => ?_
        have hx := hpriv' hap
        simp only [Finset.mem_union] at hx
        rcases hx with (h1 | h1) | h1
        · exact Finset.disjoint_left.1 hold ha h1
        · exact Finset.disjoint_left.1 hBD h1 (hzD ha)
        · exact Finset.disjoint_left.1 hzF ha h1
    | node l₁ =>
      cases hmv with
      | node hact _ =>
        simp only at hr
        have hpv : o'.priv = o.priv := by
          rcases hqp with h1 | h1
          · cases h1
          · exact h1
        rw [hpv]
        have htb := pk_eact_dom hact
        have hra := pk_adj_dom l₁ z
        rw [← hr] at hra
        rw [pk_tkn_fits hF] at hold
        refine Finset.disjoint_left.2 fun a ha hap => ?_
        have hB : a ∉ B := fun hB => Finset.disjoint_left.1 hBD hB (hps.trans hsD hap)
        have hmB : a ∉ l₁.made := fun hm => hB (hmade hm)
        simp only [Cfg.withTbl, Finset.mem_union] at ha
        rcases ha with (ha | ha) | ha
        · have := htb (Finset.mem_union_right _ ha)
          simp only [Finset.mem_union] at this
          rcases this with (h1 | h1) | h1
          · exact Finset.disjoint_left.1 hold (by simp [h1]) hap
          · exact Finset.disjoint_left.1 hold (by simp [h1]) hap
          · exact hmB h1
        · have := htb (Finset.mem_union_left _ ha)
          simp only [Finset.mem_union] at this
          rcases this with (h1 | h1) | h1
          · exact Finset.disjoint_left.1 hold (by simp [h1]) hap
          · exact Finset.disjoint_left.1 hold (by simp [h1]) hap
          · exact hmB h1
        · rcases Finset.mem_union.1 (hra ha) with h1 | h1
          · exact Finset.disjoint_left.1 hold (by simp [h1]) hap
          · exact hmB h1
    | cont _ _ _ hx => exact hx.elim
  ·

    show Disjoint (σ'.pool.dom ∪ σ'.out.dom) (o'.pool.pool.dom ∪ o'.pool.out.dom ∪ o'.priv)
    have hout : σ'.out.dom ⊆ σ.out.dom := by
      cases hmv with
      | quiet _ => exact Finset.Subset.refl _
      | node _ _ => exact Finset.Subset.refl _
      | cont _ _ _ => exact (LRel.not_cont hrel).elim
    obtain ⟨-, hσoD, -⟩ := pk_cfg_doms hP.known.pool
    rw [hσpool]
    refine Finset.disjoint_left.2 fun a ha ha' => ?_
    have haσ : a ∈ σ.pool.dom ∪ σ.out.dom := by
      rcases Finset.mem_union.1 ha with h1 | h1
      · exact Finset.mem_union_left _ h1
      · exact Finset.mem_union_right _ (hout h1)
    have haB : a ∉ B := fun hB => by
      rcases Finset.mem_union.1 haσ with h1 | h1
      · exact Finset.disjoint_left.1 hBD hB (hσD h1)
      · exact Finset.disjoint_left.1 hBD hB (hσoD h1)
    have haf : a ∉ o.free := fun hf => by
      rcases Finset.mem_union.1 haσ with h1 | h1
      · exact Finset.disjoint_left.1 hkf
          (Finset.mem_union_left _ (Finset.mem_union_left _ h1)) hf
      · exact Finset.disjoint_left.1 hkf (Finset.mem_union_right _ h1) hf
    have hx : a ∈ o.pool.pool.dom ∪ o.pool.out.dom ∪ o.priv ∨ a ∈ B ∨ a ∈ o.free := by
      rcases Finset.mem_union.1 ha' with h1 | h1
      · have h2 := hdoms' h1
        simp only [Finset.mem_union] at h2 ⊢
        tauto
      · have h2 := hpriv' h1
        simp only [Finset.mem_union] at h2 ⊢
        tauto
    rcases hx with h1 | h1 | h1
    · exact Finset.disjoint_left.1 hP.apart haσ h1
    · exact haB h1
    · exact haf h1

end

end SSA.V76b54c82.SC.Pool
