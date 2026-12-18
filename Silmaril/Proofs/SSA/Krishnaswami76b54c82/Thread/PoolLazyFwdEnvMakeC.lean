module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvMakeB.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvOldB.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdEnvMakeC
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.Named.liberal Env.liberal Known.move_env LbThr LibSt LibSt.supports_iff)
open _root_.SSA.V086d6bf5.SC.Pool (fwd_move_keys fwd_move_slotFree fwdk_bigJoin_sub fwdk_keys_of)
open _root_.SSA.V0ec8184a.SC.Pool (lib_part_smul)
open _root_.SSA.V15c66f83.SC.Pool (bigJoin_cfg0 bigJoin_cfg0_eq cfg0 cfg0_smul fitsAt_round
  shown_start_eq)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt LzSt.start tkn)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn RoundPool)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)
open _root_.SSA.Vf0941925.SC.Pool (feo_bstep_least feo_lazy_move_start feo_map_congr feo_round_move
  feo_step_N feo_tkn_mvOk)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

omit [Infinite 𝔸] in
theorem proof_fmk_made_sub (B V : Finset 𝔸) : B ⊆ B \ V ∪ (V \ (V \ B)) := by
  intro a ha
  by_cases haV : a ∈ V
  · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨haV, fun h => (Finset.mem_sdiff.1 h).2 ha⟩)
  · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨ha, haV⟩)

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]

theorem proof_fmk_lbThr_least (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hI : M.NoInvent)
    {o o' : LibSt 𝔸 S W Fml X E.Q} {B N s : Finset 𝔸} {l : MvLbl 𝔸 W Fml X}
    (h : LbThr M sem E o B N l o') (hs : Supports (↑s : Set 𝔸) o.pool) :
    ∃ N₀ : Finset 𝔸, N₀ ⊆ s ∪ B ∪ o.free ∪ l.names ∧ LbThr M sem E o B N₀ l o' := by
  cases h with
  | @out σ₂ σ₂' g₁ g₁' q t B₀ N V P l hbs hmade hnew hprod =>
    simp only at hs ⊢
    obtain ⟨N₀, hN₀, hbs₀⟩ := feo_bstep_least hW hM hI hbs hs
    refine ⟨N₀, ?_, LbThr.out hbs₀ hmade hnew hprod⟩
    intro a ha
    have h1 := hN₀ ha
    simp only [Finset.mem_union, Finset.mem_sdiff] at h1 ⊢
    by_cases haV : a ∈ V <;> tauto
  | @own σ₂ σ₂' g₁ g₁' q t B₀ N V P hst hna hnew hprod =>
    simp only at hs ⊢
    refine ⟨N, ?_, LbThr.own hst hna hnew hprod⟩
    intro a ha
    have h1 := feo_step_N hst hs hna ha
    simp only [Finset.mem_union, Finset.mem_sdiff] at h1 ⊢
    by_cases haV : a ∈ V <;> tauto

theorem proof_fmk_lbThr_pool (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hI : M.NoInvent)
    {o o' : LibSt 𝔸 S W Fml X E.Q} {B N s : Finset 𝔸} {l : MvLbl 𝔸 W Fml X}
    (h : LbThr M sem E o B N l o') (hs : Supports (↑s : Set 𝔸) o.pool) :
    Supports (↑(s ∪ B ∪ (o.free \ o'.free) ∪ l.given) : Set 𝔸) o'.pool ∧ o'.env = o.env ∧
      o'.free ⊆ o.free := by
  cases h with
  | @out σ₂ σ₂' g₁ g₁' q t B₀ N V P l hbs hmade hnew hprod =>
    simp only at hs ⊢
    refine ⟨(hbs.supports hW hM hI hs).1.mono (Finset.coe_subset.2 ?_), trivial,
      Finset.sdiff_subset⟩
    intro a ha
    have h1 := proof_fmk_made_sub B₀ V
    simp only [Finset.mem_union] at ha ⊢
    rcases ha with (ha | ha) | ha
    · exact Or.inl (Or.inl (Or.inl ha))
    · rcases Finset.mem_union.1 (h1 ha) with h2 | h2
      · exact Or.inl (Or.inl (Or.inr h2))
      · exact Or.inl (Or.inr h2)
    · exact Or.inr ha
  | @own σ₂ σ₂' g₁ g₁' q t B₀ N V P hst hna hnew hprod =>
    simp only at hs ⊢
    refine ⟨(hst.supports_made hW hI hM hs fun k v κ p hp => absurd hp (hna k v κ p)).mono
      (Finset.coe_subset.2 ?_), trivial, Finset.sdiff_subset⟩
    intro a ha
    have h1 := proof_fmk_made_sub B₀ V
    simp only [Finset.mem_union] at ha ⊢
    rcases ha with ha | ha
    · exact Or.inl (Or.inl (Or.inl ha))
    · rcases Finset.mem_union.1 (h1 ha) with h2 | h2
      · exact Or.inl (Or.inl (Or.inr h2))
      · exact Or.inl (Or.inr h2)

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_fmk_tok_slot {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
    {σ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t : 𝔸} (ht : t ∈ σ.tok.dom) :
    t ∈ tkn (σ.part g (.tok t)) := by
  obtain ⟨Q, hQ⟩ := FMap.mem_dom_iff.1 ht
  show t ∈ tkn (σ.tokPart t)
  rw [Cfg.tokPart_of hQ]
  simp [tkn, runTok]

theorem proof_fmk_whole_free {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
    {σ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml} {A : Finset 𝔸}
    (hz : BigJoin (σ.part g) σ.slots z) (hs : ∀ i ∈ σ.slots, Disjoint (tkn (σ.part g i)) A) :
    Disjoint (tkn z) A := by
  have h := fwdk_bigJoin_sub (T := σ.slots.biUnion fun i => tkn (σ.part g i)) hz
    fun i hi => Finset.subset_biUnion_of_mem (fun i => tkn (σ.part g i)) hi
  exact Disjoint.mono_left h ((Finset.disjoint_biUnion_left _ _ _).2 hs)

theorem proof_fmk_tok_free {σ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {A : Finset 𝔸}
    (hs : ∀ i ∈ σ.slots, Disjoint (tkn (σ.part g i)) A) : Disjoint σ.tok.dom A :=
  Finset.disjoint_left.2 fun t ht htA =>
    Finset.disjoint_left.1 (hs (.tok t) (Cfg.tok_mem_slots.2 ht)) (proof_fmk_tok_slot ht) htA

theorem proof_fmk_start (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    {start : Prop}
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop)
    (H : FwdHyp M sem E own G Rs F τz d Jr) (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸))
    (gh : BkGh 𝔸) (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (D : Finset 𝔸) (σr σr' : Cfg 𝔸 S W Fml Zr) (q q' : (Env.goOn M sem E F d).Q)
    (B N : Finset 𝔸) (lb : MvLbl 𝔸 W Fml Zr) (l₀ : MvLbl 𝔸 W Fml Y) (z : Part 𝔸 W Fml)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) (acc : Bool)
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, q) l)
    (hfit : FitsAt sem σr q.2.1 z) (hl : LRel NoRes lb l₀)
    (hm : BsEnv sem (Env.liberal M sem E F) q B N l₀ acc q')
    (hq1 : q'.1 = q.1) (hlb : LbThr M sem E q.2.2 B N l₀ q'.2.2)
    (hacc : acc = true → F q.2.2.env)
    (hMv : Move sem σr q.2.1 lb σr' q'.2.1) (hF : Fits sem σr' q'.2.1)
    (hB : Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1))
    (hgv : Disjoint (θ • lb).given x.env.free)
    (hstart : q.1.pool = FMap.empty) :
    FwdMoveTo M sem E own G Rs F τz d θ pre start D acc (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') l := by
  have hW := H.back.w1
  have hsem := H.back.semEq
  have hNE := H.back.named
  have libN : (Env.liberal M sem E F).Named G :=
    Env.Named.liberal hW H.back.pers H.back.equiv H.back.noInv hsem hNE H.fEq
  have hgoOn : (Env.goOn M sem E F d).move q B N lb acc q' := Or.inr ⟨l₀, hl, hm⟩
  have hK : Known (Env.goOn M sem E F d) (D ∪ N ∪ supp (𝔸 := 𝔸) z.1) σr' q' :=
    Known.move_env z hat.knownR hgoOn hMv
  obtain ⟨hgeq, hneq⟩ := hl.names_noRes
  obtain ⟨ρ, g, o⟩ := q
  obtain ⟨ρ', g', o'⟩ := q'
  simp only at hq1 hlb hacc hMv hF hstart hfit hK hgoOn
  obtain ⟨Dl, σ, ql⟩ := l
  have hql : ql = Sum.inl x := hat.st
  subst hql

  have hm0 := hm
  cases hm0 with
  | @take _ _ _ _ _ _ _ s _ _ _ _ hout _ _ _ =>
    have h1 := congrArg (fun σ : Cfg 𝔸 S W Fml Y => σ.out.val s) hq1
    simp only [Cfg.dropTok, Cfg.dropOut, FMap.val_erase_self, hout] at h1
    exact absurd h1 (by simp)
  | env hlibmv _ hok hprod =>
  clear hq1

  rcases hat.phase with ⟨-, gx, sn, hx, hgx, hP⟩ | ⟨hne, -⟩
  swap
  · exact absurd hstart hne
  have hρ : ρ = cfg0 S Y := hat.rest_cfg0 hx
  subst hρ

  have hpre : pre = [] := by
    rcases pre with _ | ⟨b, pre⟩
    · rfl
    · have h := hat.proph.wait b List.mem_cons_self
      rw [hx] at h
      simp [LzSt.start] at h
  subst hpre
  have hgfree := hat.gFree
  have htkf := hat.tkFree
  have hlibf := hat.libFree
  generalize he : x.env = e at hx hgx hP hgv hgfree htkf hlibf
  subst hx
  subst hgx

  obtain ⟨s, hsD, hsσ, hsq, hsθ⟩ := hat.names
  have hso : Supports (↑s : Set 𝔸) o :=
    fun π hπ => congrArg (fun q : (Env.goOn M sem E F d).Q => q.2.2) (hsq π hπ)
  have hGDl : G ⊆ Dl := hP.seen.2.1.trans hP.seen.1
  have hGD : G ⊆ D := hat.gKnown
  obtain ⟨zl, hzl⟩ := hat.fitL
  rw [shown_start_eq] at hzl
  have hsl0 : ∀ i ∈ σ.slots, Disjoint (tkn (σ.part ((Env.liberal M sem E F).part e) i)) e.free :=
    fun i hi => by have := hat.slotFree i hi; rw [shown_start_eq] at this; exact this
  have hge : g = (Env.liberal M sem E F).part o := bigJoin_cfg0_eq (X := Y) hat.prodR
  have hg' : g' = (Env.liberal M sem E F).part o' := bigJoin_cfg0_eq (X := Y) hprod

  set V : Finset 𝔸 := Dl ∪ supp (𝔸 := 𝔸) zl.1 ∪ e.free with hV
  have hFi : ((↑V : Set 𝔸)ᶜ).Infinite := (Finset.finite_toSet V).infinite_compl
  set A : Finset 𝔸 := D.filter fun a => θ a ∈ Dl with hA
  obtain ⟨θ', hθ'A, hθ'B⟩ := Sys.exists_perm_into θ A N hFi
  have hBA : ∀ a ∈ B, a ∉ A := fun a ha hA' =>
    Finset.disjoint_left.1 hB ha (Finset.mem_union_left _ (Finset.mem_filter.1 hA').1)
  have hBN : B ⊆ N := hlb.known hW
  have hBV : Disjoint (B.map θ'.toEmbedding) V := by
    rw [Finset.disjoint_left]
    intro b hb hbV
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hb
    exact hθ'B a (hBN ha) (hBA a ha) hbV
  have hsA : ∀ a ∈ s, a ∈ A := fun a ha => Finset.mem_filter.2 ⟨hsD ha, hsθ a ha⟩
  have hGA : ∀ a ∈ G, a ∈ A := fun a ha =>
    Finset.mem_filter.2 ⟨hGD ha, by rw [hat.fixG a ha]; exact hGDl ha⟩
  have hθ'G : ∀ a ∈ G, θ' a = a := fun a ha => (hθ'A a (hGA a ha)).trans (hat.fixG a ha)
  have hθ's : ∀ a ∈ (↑s : Set 𝔸), θ' a = θ a := fun a ha => hθ'A a (hsA a ha)
  have hθ'σ : θ' • σr = θ • σr := hsσ.smul_eq_of_eqOn hθ's
  have hθ'o : θ' • o = e := (hso.smul_eq_of_eqOn hθ's).trans hat.env.symm
  subst hθ'o

  have hgs : lb.given ⊆ s := hMv.given_subset hsσ
  have hgθ : (θ' • l₀).given = (θ • lb).given := by
    rw [MvLbl.given_smul, MvLbl.given_smul, ← hgeq]
    exact feo_map_congr fun a ha => hθ's a (Finset.mem_coe.2 (hgs ha))
  have hpart : ∀ q : (Env.liberal M sem E F).Q,
      (Env.liberal M sem E F).part (θ' • q) = θ' • (Env.liberal M sem E F).part q :=
    fun q => lib_part_smul θ' q

  have hlb' := hlb.smul H.back.equiv hsem hNE hθ'G
  have hsn : Supports (↑sn : Set 𝔸) (θ' • o).pool :=
    fun π hπ => congrArg LibSt.pool (hP.seen.2.2.1 π hπ)
  have hfs : (θ' • o).free ⊆ sn := hat.freeSeen
  have hsnF : Supports (↑sn : Set 𝔸) (θ' • o) := by
    obtain ⟨h1, h2, h3, -, h5⟩ := LibSt.supports_iff.1 hP.seen.2.2.1
    exact LibSt.supports_iff.2 ⟨h1, h2, h3, hfs, h5⟩
  obtain ⟨N₁, hN₁, hlb₁⟩ := proof_fmk_lbThr_least hW H.back.pers H.back.noInv hlb' hsn
  have hfsub : (θ' • o').free ⊆ (θ' • o).free :=
    (proof_fmk_lbThr_pool hW H.back.pers H.back.noInv hlb₁ hsn).2.2
  set B' : Finset 𝔸 := B.map θ'.toEmbedding with hB'

  have htbl : (θ' • σr).toTbl = σ.toTbl := by rw [hθ'σ]; exact hat.tbl_start
  have hR : RoundPool τz (θ' • σr) σ := by rw [hθ'σ]; exact hat.round
  obtain ⟨lz, σ', hlz, hmvl, hR', htbl'⟩ := feo_round_move hsem hR htbl hl hMv
  obtain ⟨-, hnz⟩ := hlz.names_noRes
  have hmvl' : Move sem σ ((Env.liberal M sem E F).part (θ' • o)) lz σ'
      ((Env.liberal M sem E F).part (θ' • o')) := by
    rw [hpart, hpart, ← hge, ← hg']; exact hmvl
  have hok' : MvOk sem ((Env.liberal M sem E F).part (θ' • o)) (θ' • l₀) ((Env.liberal M sem E F).part (θ' • o')) := by
    rw [hpart, hpart]; exact hok.smul hsem θ'
  have hacc' : acc = true → F (θ' • o).env := fun h => H.fEq θ' hθ'G _ (hacc h)
  have hfitσ : Fits sem σ' ((Env.liberal M sem E F).part (θ' • o')) := by
    obtain ⟨w, hw⟩ := hF.smul hsem θ'
    rw [hg', ← hpart] at hw
    exact ⟨w, fitsAt_round hR' htbl' hw⟩
  have hd : Disjoint B' (Dl ∪ supp (𝔸 := 𝔸) zl.1) := hBV.mono_right Finset.subset_union_left
  have hN₁' : N₁ ⊆ sn ∪ B' ∪ lz.names := by
    rw [hnz]
    intro a ha
    have h1 := hN₁ ha
    simp only [Finset.mem_union] at h1 ⊢
    rcases h1 with ((h1 | h1) | h1) | h1
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h1)
    · exact Or.inl (Or.inl (hfs h1))
    · exact Or.inr h1
  have hmove := feo_lazy_move_start (G := G) (Rs := Rs) hlz hlb₁ hacc' hok' hN₁' hzl hmvl'
    hfitσ hd
  have hlgv : Disjoint lz.given (θ' • o).free := by
    rw [hlz.names_noRes.1, hgθ]; exact hgv
  have hkf0 : Disjoint (σ.pool.dom ∪ σ.tok.dom ∪ σ.out.dom) (θ' • o).free := by
    have h1 := fwdk_keys_of hat.keyFree
    refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨?_, proof_fmk_tok_free hsl0⟩, ?_⟩
    · exact h1.mono_left (Finset.subset_union_left.trans (Finset.subset_union_left.trans
        Finset.subset_union_left))
    · exact h1.mono_left (Finset.subset_union_right.trans (Finset.subset_union_left.trans
        Finset.subset_union_left))
  have hP' := PreStart.make hW H.back.noInv H.back.pers hNE hP hsnF hlibf hgfree hkf0
    (proof_fmk_whole_free hzl.prod hsl0) hzl hmvl' hfitσ hd hlz (bigJoin_cfg0 (X := Y) _)
    (Or.inl ⟨hlb₁, hacc'⟩) hlgv (Known.move hat.knownL hmove)

  have hmade := libN.made (s ∪ G) o B N l₀ acc o' Finset.subset_union_right
    (hso.mono (by intro a ha; exact Finset.mem_coe.2 (Finset.mem_union_left _ ha))) hlibmv
  set s₀ : Finset 𝔸 := s ∪ G ∪ B ∪ l₀.given with hs₀
  have ho'S : Supports (↑s₀ : Set 𝔸) o' := hmade.1
  have hl₀S : l₀.names ⊆ s₀ := MvLbl.supports_iff.1 hmade.2
  have hg'S : Supports (↑s₀ : Set 𝔸) g' := fun π hπ => by
    rw [hg']
    exact (libN.part π (fun a ha => hπ a (by simp [s₀, ha])) o').symm.trans
      (congrArg (Env.liberal M sem E F).part (ho'S π hπ))
  have hstS : Supports (↑s₀ : Set 𝔸)
      ((cfg0 S Y, g', o') : (Env.goOn M sem E F d).Q) := fun π hπ =>
    Prod.ext (cfg0_smul π) (Prod.ext (hg'S π hπ) (ho'S π hπ))
  have hσ'S : Supports (↑s₀ : Set 𝔸) σr' :=
    hMv.supports (hsσ.mono (Finset.coe_subset.2 (Finset.subset_union_left.trans
      (Finset.subset_union_left.trans Finset.subset_union_left)))) (by rw [hneq]; exact hl₀S)
  have hs₀D : s₀ ⊆ D ∪ N ∪ supp (𝔸 := 𝔸) z.1 := by
    intro a ha
    simp only [s₀, Finset.mem_union] at ha ⊢
    rcases ha with ((ha | ha) | ha) | ha
    · exact Or.inl (Or.inl (hsD ha))
    · exact Or.inl (Or.inl (hGD ha))
    · exact Or.inl (Or.inr (hBN ha))
    · exact Or.inl (Or.inl (hsD (hgs (hgeq ▸ ha))))
  have hB'N₁ : B' ⊆ N₁ := hlb₁.known hW
  have hnames : ∃ s₁ : Finset 𝔸, s₁ ⊆ D ∪ N ∪ supp (𝔸 := 𝔸) z.1 ∧ Supports (↑s₁ : Set 𝔸) σr' ∧
      Supports (↑s₁ : Set 𝔸) ((cfg0 S Y, g', o') : (Env.goOn M sem E F d).Q) ∧
      ∀ a ∈ s₁, θ' a ∈ Dl ∪ N₁ ∪ supp (𝔸 := 𝔸) zl.1 := by
    refine ⟨s₀, hs₀D, hσ'S, hstS, ?_⟩
    intro a ha
    simp only [s₀, Finset.mem_union] at ha
    rcases ha with ((ha | ha) | ha) | ha
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by rw [hθ's a ha]; exact hsθ a ha))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by rw [hθ'G a ha]; exact hGDl ha))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hB'N₁ (Finset.mem_map_of_mem _ ha)))
    · have ha' : a ∈ s := hgs (hgeq ▸ ha)
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (by rw [hθ's a ha']; exact hsθ a ha'))

  have hlib : ∃ s₂ : Finset 𝔸, Supports (↑s₂ : Set 𝔸) (θ' • o').pool ∧
      Supports (↑s₂ : Set 𝔸) (θ' • o').env ∧ Disjoint s₂ (θ' • o').free := by
    obtain ⟨s₁, hs₁p, hs₁e, hs₁f⟩ := hlibf
    obtain ⟨hp1, he1, -⟩ := proof_fmk_lbThr_pool hW H.back.pers H.back.noInv hlb₁ hs₁p
    refine ⟨s₁ ∪ B' ∪ ((θ' • o).free \ (θ' • o').free) ∪ (θ' • l₀).given, hp1, ?_, ?_⟩
    · erw [he1]
      exact hs₁e.mono (Finset.coe_subset.2 (Finset.subset_union_left.trans
        (Finset.subset_union_left.trans Finset.subset_union_left)))
    refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2
      ⟨hs₁f.mono_right hfsub, ?_⟩, Finset.sdiff_disjoint⟩, ?_⟩
    · exact (hBV.mono_right Finset.subset_union_right).mono_right hfsub
    · rw [hgθ]; exact hgv.mono_right hfsub
  have hnc : ∀ t (y : Y) p o, θ' • l₀ ≠ MvLbl.cont t y p o := by
    intro t y p o h
    cases hl with
    | quiet => simp only [MvLbl.smul_quiet] at h; cases h
    | node _ => simp only [MvLbl.smul_node] at h; cases h
    | cont _ _ _ h' => exact h'.elim
  have hmd : (θ' • l₀).made = ∅ := hlb₁.made_eq
  have htk : Disjoint (tkn ((Env.liberal M sem E F).part (θ' • o'))) (θ' • o').free := by
    refine Disjoint.mono_right hfsub ?_
    refine Finset.disjoint_of_subset_left (feo_tkn_mvOk hok' hmd hnc) ?_
    refine Finset.disjoint_union_left.2 ⟨htkf, ?_⟩
    rw [hgθ]; exact hgv
  have hθg : θ' • g' = (Env.liberal M sem E F).part (θ' • o') := by rw [hg', hpart]

  have hmadeD : Disjoint lz.made (θ' • o).free := by
    rw [LRel.made_noRes hlz, hmd]; exact Finset.disjoint_empty_left _
  have hkf : Disjoint (σ'.pool.dom ∪ σ'.out.dom ∪ σ'.lk.dom ∪ σ'.th.dom) (θ' • o').free := by
    refine Disjoint.mono_right hfsub ?_
    exact Disjoint.mono_left (fwd_move_keys hmvl')
      (Finset.disjoint_union_left.2 ⟨fwdk_keys_of hat.keyFree, hmadeD⟩)
  have hsf : ∀ i ∈ σ'.slots,
      Disjoint (tkn (σ'.part ((Env.liberal M sem E F).part (θ' • o')) i)) (θ' • o').free :=
    fun i hi => Disjoint.mono_right hfsub
      (fwd_move_slotFree hmvl' hzl hfitσ (fwdk_keys_of hat.keyFree) hsl0 hmadeD i hi)
  refine ⟨θ', [], gh, LzSt.start S Y ((Env.liberal M sem E F).part (θ' • o')) (θ' • o')
    (sn ∪ B' ∪ lz.names), _, _, hmove, Relation.ReflTransGen.refl,
    fun a ha hθa => hθ'A a (Finset.mem_filter.2 ⟨ha, hθa⟩), ?_,
    PreLink.of_mem fun _ hb => absurd hb List.not_mem_nil⟩
  exact fwdAt_start_at gh hθ'G hnames (hGD.trans (Finset.subset_union_left.trans
    Finset.subset_union_left)) rfl hR' htbl' rfl hP' hθg hlib htk (hgfree.mono_right hfsub)
    hkf hsf (hfsub.trans (hfs.trans (Finset.subset_union_left.trans Finset.subset_union_left)))
    (Known.move hat.knownL hmove) hK hfitσ hF

end

end SSA.V76b54c82.SC.Pool
