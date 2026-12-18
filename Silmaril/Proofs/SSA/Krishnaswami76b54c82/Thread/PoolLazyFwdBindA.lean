module

public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBackBind.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdLoose.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdShareA.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdW.Thms
public import Silmaril.SSA.KrishnaswamiPoolEnvHeap.Thread.PoolEnvHeap.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdBindA
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal FinPerm.mul_swap_conj Fits.valSwap LibSt LibSt.smul_def
  LibSt.supports_iff)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt LzSt.bind LzSt.seen_subset LzSt.supports_bind LzSt.supports_iff
  bdPerm tkn)
open _root_.SSA.V35c1ddb8.SC.Pool (FMap.smul_val_of_fix LzSt.bind_bound LzSt.bind_made
  LzSt.bind_wait_ssub LzSt.fresh_of_supp LzSt.mem_bind_wait Proph map_swap_of_fixes tkn_smul
  tkn_subset_of_supports)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn LibSt.noFree LzSt.noFree)
open _root_.SSA.Ve2a996fe.SC.Pool (BackInv BackInv.bind_one LzSt.bind_shown_tok LzSt.shown_smul)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

omit [Infinite 𝔸] in
theorem proof_fbd_swap_comm {a b c d : 𝔸} (h1 : c ≠ a) (h2 : c ≠ b) (h3 : d ≠ a) (h4 : d ≠ b) :
    FinPerm.swap a b * FinPerm.swap c d = FinPerm.swap c d * FinPerm.swap a b := by
  have := FinPerm.mul_swap_conj (FinPerm.swap a b) c d
  rwa [FinPerm.swap_apply_of_ne_of_ne h1 h2, FinPerm.swap_apply_of_ne_of_ne h3 h4] at this

omit [Infinite 𝔸] in
theorem proof_fbd_comm {w u : 𝔸} : ∀ L : List (𝔸 × 𝔸),
    (∀ b ∈ L, b = (w, u) ∨ (b.1 ≠ w ∧ b.1 ≠ u ∧ b.2 ≠ w ∧ b.2 ≠ u)) →
    bdPerm L * FinPerm.swap w u = FinPerm.swap w u * bdPerm L
  | [], _ => by simp [bdPerm]
  | b :: L, h => by
    have e : bdPerm (b :: L) = FinPerm.swap b.1 b.2 * bdPerm L := by simp [bdPerm]
    have ih := proof_fbd_comm L fun c hc => h c (List.mem_cons_of_mem _ hc)
    have hb : FinPerm.swap b.1 b.2 * FinPerm.swap w u =
        FinPerm.swap w u * FinPerm.swap b.1 b.2 := by
      rcases h b List.mem_cons_self with hb | ⟨h1, h2, h3, h4⟩
      · rw [hb]
      · exact (proof_fbd_swap_comm h1 h2 h3 h4).symm
    rw [e, mul_assoc, ih, ← mul_assoc, hb, mul_assoc]

omit [Infinite 𝔸] in
theorem proof_fbd_bdPerm_erase {w u : 𝔸} : ∀ L : List (𝔸 × 𝔸), (w, u) ∈ L →
    (∀ b ∈ L, b = (w, u) ∨ (b.1 ≠ w ∧ b.1 ≠ u ∧ b.2 ≠ w ∧ b.2 ≠ u)) →
    bdPerm L = bdPerm (L.erase (w, u)) * FinPerm.swap w u
  | [], hm, _ => by simp at hm
  | b :: L, hm, h => by
    have e : ∀ L' : List (𝔸 × 𝔸), bdPerm (b :: L') = FinPerm.swap b.1 b.2 * bdPerm L' :=
      fun L' => by simp [bdPerm]
    by_cases hb : b = (w, u)
    · subst hb
      rw [List.erase_cons_head, e, proof_fbd_comm L fun c hc => h c (List.mem_cons_of_mem _ hc)]
    · have hm' : (w, u) ∈ L := (List.mem_cons.1 hm).resolve_left (Ne.symm hb)
      have he : (b :: L).erase (w, u) = b :: L.erase (w, u) := by
        simp [hb]
      rw [he, e, e, proof_fbd_bdPerm_erase L hm' fun c hc => h c (List.mem_cons_of_mem _ hc),
        mul_assoc]

theorem proof_fbd_tkn_part {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)]
    {X : Type u} {σ : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} (h : g'.2 = g.2)
    (i : Slot 𝔸) : tkn (σ.part g' i) = tkn (σ.part g i) := by
  cases i with
  | env =>
    show tkn g' = tkn g
    unfold tkn
    rw [h]
  | _ => rfl

omit [Infinite 𝔸] in
theorem proof_fbd_noFree_bind {Q : Type u} [MulAction (FinPerm 𝔸) Q]
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q)) (w u : 𝔸) :
    (LzSt.noFree x).bind w u = (SSA.Vc314fd3e.SC.Pool.LzSt.noFree (x.bind w u)) := by
  have e : FinPerm.swap w u • (LibSt.noFree x.env) = (LibSt.noFree (FinPerm.swap w u • x.env)) := by
    simp only [LibSt.smul_def, LibSt.noFree, Finset.map_empty]
  simp only [LzSt.bind, LzSt.noFree, e]

theorem proof_fbd_fresh {Q : Type u} [MulAction (FinPerm 𝔸) Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
    {gh : BkGh 𝔸} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q)} {pre : List (𝔸 × 𝔸)} {gL gE : Part 𝔸 W Fml}
    (hW : NomSepAlg.W1 𝔸 W) (hI : BackInv (Q := Q) sem own G gh D σ (LzSt.noFree x) gL gE)
    (hfs : x.env.free ⊆ x.seen) (hP : Proph pre x) {w u : 𝔸} (hb : (w, u) ∈ pre) :
    ∃ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) x ∧ Supports (↑s₀ : Set 𝔸) (LzSt.noFree x) ∧ u ∉ s₀ := by
  let s₀ := x.seen ∪ (x.bound.map Prod.fst).toFinset ∪ (x.bound.map Prod.snd).toFinset
  have hss : x.seen ⊆ s₀ := Finset.subset_union_left.trans Finset.subset_union_left
  have hss' : (↑x.seen : Set 𝔸) ⊆ ↑s₀ := Finset.coe_subset.2 hss
  have hpool : Supports (↑x.seen : Set 𝔸) x.pool := hI.seenPool
  have hprod : Supports (↑x.seen : Set 𝔸) x.prod := hI.seenProd
  obtain ⟨e1, e2, e3, -, e5⟩ := LibSt.supports_iff.1 hI.seenEnv
  have henv : Supports (↑x.seen : Set 𝔸) x.env := LibSt.supports_iff.2 ⟨e1, e2, e3, hfs, e5⟩
  have hpark : Supports (↑x.seen : Set 𝔸) x.park := by
    obtain ⟨r₀, hr₀⟩ := hI.parkRest
    have hr₀' : Join r₀ x.park x.pool.rest := hr₀
    have h1 : supp (𝔸 := 𝔸) x.pool.rest ⊆ x.seen :=
      supports_iff_supp.1 (fun π hπ => congrArg Cfg.rest (hpool π hπ))
    rw [part_W1 hW _ _ _ hr₀'] at h1
    exact supports_iff_supp.2 (Finset.subset_union_right.trans h1)
  have hbd : ∀ b ∈ x.bound, b.1 ∈ s₀ ∧ b.2 ∈ s₀ := fun b hb' =>
    ⟨Finset.mem_union_left _ (Finset.mem_union_right _
        (List.mem_toFinset.2 (List.mem_map_of_mem hb'))),
      Finset.mem_union_right _ (List.mem_toFinset.2 (List.mem_map_of_mem hb'))⟩
  refine ⟨s₀, LzSt.supports_iff.2 ⟨hpool.mono hss', hprod.mono hss', henv.mono hss',
      hI.seenWait.trans hss, hI.seenPriv.trans hss, hbd, hss, hpark.mono hss'⟩,
    LzSt.supports_iff.2 ⟨hpool.mono hss', hprod.mono hss',
      LibSt.supports_iff.2 ⟨e1.mono hss', e2.mono hss', e3.mono hss', Finset.empty_subset _,
        e5.trans hss⟩,
      hI.seenWait.trans hss, hI.seenPriv.trans hss, hbd, hss, hpark.mono hss'⟩, ?_⟩
  intro h
  rcases Finset.mem_union.1 h with h | h
  · rcases Finset.mem_union.1 h with h | h
    · exact hP.seen _ hb h
    · obtain ⟨c, hc, hcu⟩ := List.mem_map.1 (List.mem_toFinset.1 h)
      exact (hP.apart _ hb c hc).1 hcu.symm
  · obtain ⟨c, hc, hcu⟩ := List.mem_map.1 (List.mem_toFinset.1 h)
    exact (hP.apart _ hb c hc).2 hcu.symm

set_option maxHeartbeats 1000000 in
theorem proof_fbd_one {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {Jr : Zr → Part 𝔸 W Fml → Prop}
    (H : FwdHyp M sem E own G Rs F τz d Jr) {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)}
    {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {Dl : Finset 𝔸} {σl : Cfg 𝔸 S W Fml Z} {w u : 𝔸}
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r (Dl, σl, Sum.inl x))
    (hb : (w, u) ∈ pre) (huD : u ∈ Dl) :
    w ∈ x.wait ∧ (∃ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) x ∧ u ∉ s₀) ∧
    (shown (x.bind w u)).2 = (shown x).2 ∧ (x.bind w u).priv = x.priv ∧
    (x.bind w u).wait ⊆ x.wait ∧
    bdPerm (pre.erase (w, u)) • (x.bind w u).pool = bdPerm pre • x.pool ∧
    bdPerm (pre.erase (w, u)) • (x.bind w u).park = bdPerm pre • x.park ∧
    FwdAtW M sem E own G Rs F τz d θ (pre.erase (w, u)) gh (x.bind w u) r
      (Dl, σl, Sum.inl (x.bind w u)) := by
  have hP := hat.proph
  have hw : w ∈ x.wait := hP.wait _ hb
  have hph : BackInv (Q := E.Q) sem own G gh Dl σl (LzSt.noFree x) ((Env.liberal M sem E F).part x.env)
      (E.part x.env.env) ∧ r.2.2.1.pool ≠ FMap.empty ∧ r.2.1.out = FMap.empty := by
    rcases hat.phase with ⟨-, g, sn, hx, -⟩ | ⟨h1, h2, h3⟩
    · exfalso
      have h0 := congrArg LzSt.wait hx
      have h0' : x.wait = ∅ := h0
      rw [h0'] at hw
      exact Finset.notMem_empty _ hw
    · exact ⟨h3, h1, h2⟩
  obtain ⟨hI, hrp, hro⟩ := hph
  obtain ⟨s₀, hs₀, hs₀n, hus₀⟩ := proof_fbd_fresh H.back.w1 hI hat.freeSeen hP hb
  have hu : ∃ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) x ∧ u ∉ s₀ := ⟨s₀, hs₀, hus₀⟩
  have hun : ∃ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) (LzSt.noFree x) ∧ u ∉ s₀ := ⟨s₀, hs₀n, hus₀⟩
  obtain ⟨-, hus, -⟩ := LzSt.fresh_of_supp hu
  have hwsub : (x.bind w u).wait ⊆ x.wait := (LzSt.bind_wait_ssub hw hu).1.subset
  have hwn : w ∉ (x.bind w u).wait := (LzSt.bind_wait_ssub hw hu).2
  obtain ⟨hs₀pool, hs₀prod, -, -, hs₀priv, -, -, hs₀park⟩ := LzSt.supports_iff.1 hs₀
  have hfix : ∀ a, a ≠ w → a ≠ u → FinPerm.swap w u a = a := fun a h1 h2 =>
    FinPerm.swap_apply_of_ne_of_ne h1 h2
  have hβinv : (FinPerm.swap w u)⁻¹ = FinPerm.swap w u := FinPerm.swap_inv w u
  have hwseen : w ∈ x.seen := hI.seenWait hw
  have hnus : ∀ {a}, a ∈ x.seen → a ≠ u := fun h e => hus (e ▸ h)
  have hnu : ∀ {a}, a ∈ s₀ → a ≠ u := fun h e => hus₀ (e ▸ h)
  have hnw : ∀ {a}, a ∉ x.wait → a ≠ w := fun h e => h (e ▸ hw)
  have hdw : ∀ {A : Finset 𝔸} {a}, Disjoint A x.wait → a ∈ A → a ≠ w := fun hd ha =>
    hnw (Finset.disjoint_left.1 hd ha)

  obtain ⟨sσ, hsσ, hdσ⟩ := hI.conf
  have hσw : ∀ {a}, a ∈ sσ → a ≠ w := fun h e =>
    Finset.disjoint_left.1 hdσ h (Finset.mem_union_left _ (e ▸ hw))
  have hσT := Cfg.supports_tbl hsσ
  have hxT := Cfg.supports_tbl hs₀pool

  have hlk : ∀ ℓ ∈ x.pool.lk.dom, ℓ ≠ w ∧ ℓ ≠ u := fun ℓ h =>
    ⟨hdw hI.ownWait (Finset.mem_union_left _ h),
      hnu (FMap.dom_subset_of_supports (Tbl.supports_iff.1 hxT).1 h)⟩
  have hth : ∀ a ∈ x.pool.th.dom, a ≠ w ∧ a ≠ u := fun a h =>
    ⟨hdw hI.ownWait (Finset.mem_union_right _ h),
      hnu (FMap.dom_subset_of_supports (Tbl.supports_iff.1 hxT).2 h)⟩
  have hpv : ∀ a ∈ x.priv, a ≠ w ∧ a ≠ u := fun a h => ⟨hdw hI.privWait h, hnu (hs₀priv h)⟩
  have hpkL : ∀ ℓ ∈ x.park.2.2.1.dom, ℓ ≠ w ∧ ℓ ≠ u := fun ℓ h => by
    obtain ⟨-, R, hR⟩ := hI.deadLk ℓ h
    exact ⟨hσw (Tbl.supports_lk hσT hR).1, hnu (FMap.dom_subset_of_supports
      (fun π hπ => congrArg (fun q : Part 𝔸 W Fml => q.2.2.1) (hs₀park π hπ)) h)⟩
  have hpkT : ∀ a ∈ x.park.2.1.dom, a ≠ w ∧ a ≠ u := fun a h => by
    obtain ⟨-, Q, hQ⟩ := hI.deadTh a h
    exact ⟨hσw (Tbl.supports_th hσT hQ).1, hnu (FMap.dom_subset_of_supports
      (fun π hπ => congrArg (fun q : Part 𝔸 W Fml => q.2.1) (hs₀park π hπ)) h)⟩
  have htk : ∀ a ∈ tkn x.prod, a ≠ w ∧ a ≠ u := fun a h =>
    ⟨hdw hI.tkWait h, hnu (tkn_subset_of_supports hs₀prod h)⟩
  have hpd : ∀ a ∈ x.pool.pool.dom, a ≠ w ∧ a ≠ u := fun a h =>
    ⟨hdw (hI.restThr.mono_right Finset.subset_union_right) h,
      hnu (FMap.dom_subset_of_supports (fun π hπ => congrArg Cfg.pool (hs₀pool π hπ)) h)⟩

  obtain ⟨sL, -, hsL, hsLseen, hsLw⟩ := hI.libFix
  have hfixL : ∀ a ∈ sL, FinPerm.swap w u a = a := fun a h =>
    hfix a (hdw hsLw h) (hnus (hsLseen h))
  have hfixF : ∀ a ∈ x.env.free, FinPerm.swap w u a = a := fun a h =>
    hfix a (hdw hat.freeWait h) (hnus (hat.freeSeen h))
  have hyenv : (x.bind w u).env = x.env := by
    obtain ⟨h1, h2, h3, -, h5⟩ := LibSt.supports_iff.1 hsL
    have hsub : (↑sL : Set 𝔸) ⊆ ↑(sL ∪ x.env.free) :=
      Finset.coe_subset.2 Finset.subset_union_left
    have hsupp : Supports (↑(sL ∪ x.env.free) : Set 𝔸) x.env :=
      LibSt.supports_iff.2 ⟨h1.mono hsub, h2.mono hsub, h3.mono hsub,
        Finset.subset_union_right, h5.trans Finset.subset_union_left⟩
    exact hsupp _ fun a ha => by
      rcases Finset.mem_union.1 (Finset.mem_coe.1 ha) with h | h
      · exact hfixL a h
      · exact hfixF a h
  have hlkd : (x.bind w u).pool.lk.dom = x.pool.lk.dom := map_swap_of_fixes hlk
  have hthd : (x.bind w u).pool.th.dom = x.pool.th.dom := map_swap_of_fixes hth
  have hpriv : (x.bind w u).priv = x.priv := map_swap_of_fixes hpv
  have hparkL : (x.bind w u).park.2.2.1.dom = x.park.2.2.1.dom := map_swap_of_fixes hpkL
  have hparkT : (x.bind w u).park.2.1.dom = x.park.2.1.dom := map_swap_of_fixes hpkT
  have hpdd : (x.bind w u).pool.pool.dom = x.pool.pool.dom := map_swap_of_fixes hpd
  have htkn : tkn (x.bind w u).prod = tkn x.prod := (tkn_smul _ _).trans (map_swap_of_fixes htk)
  have hsh2 : (shown (x.bind w u)).2 = (shown x).2 := LzSt.bind_shown_tok hI.shWait hw hu
  have hfml : ∀ R : Fml, supp R ⊆ sσ → supp R ⊆ s₀ → FinPerm.swap w u • R = R :=
    fun R h1 h2 => supp_supports R _ fun a ha => hfix a (hσw (h1 ha)) (hnu (h2 ha))

  have hnd : pre.Nodup := List.Nodup.of_map Prod.fst hat.preFst
  have hmem' : ∀ b, b ∈ pre.erase (w, u) ↔ b ≠ (w, u) ∧ b ∈ pre := fun b => hnd.mem_erase_iff
  have happ : ∀ b ∈ pre, b ≠ (w, u) → b.1 ≠ w ∧ b.1 ≠ u ∧ b.2 ≠ w ∧ b.2 ≠ u := fun b hb' hne =>
    ⟨fun e => hne (List.inj_on_of_nodup_map hat.preFst hb' hb e),
      hnus (hI.seenWait (hP.wait b hb')),
      fun e => hP.seen b hb' (e ▸ hwseen),
      fun e => hne (List.inj_on_of_nodup_map hP.nodup hb' hb e)⟩
  have hρ : bdPerm pre = bdPerm (pre.erase (w, u)) * FinPerm.swap w u :=
    proof_fbd_bdPerm_erase pre hb fun b hb' => by
      by_cases hne : b = (w, u)
      · exact Or.inl hne
      · exact Or.inr (happ b hb' hne)
  have hsubl : (pre.erase (w, u)).Sublist pre := List.erase_sublist
  have hpool' : bdPerm (pre.erase (w, u)) • (x.bind w u).pool = bdPerm pre • x.pool := by
    rw [hρ, mul_smul]; rfl
  have hpark' : bdPerm (pre.erase (w, u)) • (x.bind w u).park = bdPerm pre • x.park := by
    rw [hρ, mul_smul]; rfl
  refine ⟨hw, hu, hsh2, hpriv, hwsub, hpool', hpark', ?_⟩
  have hPool := hat.rest
  have hTbl := hat.tbl
  exact
    { fixG := hat.fixG
      names := hat.names
      restOut := hat.restOut
      gKnown := hat.gKnown
      st := rfl
      env := hyenv.trans hat.env
      round := hat.round
      proph :=
        { wait := fun b hb' => by
            obtain ⟨hne, hb''⟩ := (hmem' b).1 hb'
            obtain ⟨h1, h2, -, -⟩ := happ b hb'' hne
            rw [LzSt.mem_bind_wait, hfix _ h1 h2]
            exact ⟨h2, hP.wait b hb''⟩
          seen := fun b hb' hs => by
            obtain ⟨hne, hb''⟩ := (hmem' b).1 hb'
            obtain ⟨-, -, h3, h4⟩ := happ b hb'' hne
            have h' : b.2 ∈ x.seen.map (FinPerm.swap w u).toEmbedding := hs
            rw [FinPerm.mem_map, hβinv, hfix _ h3 h4] at h'
            exact hP.seen b hb'' h'
          nodup := List.Nodup.sublist (hsubl.map _) hP.nodup
          apart := fun b hb' c hc => by
            obtain ⟨hne, hb''⟩ := (hmem' b).1 hb'
            obtain ⟨-, -, h3, h4⟩ := happ b hb'' hne
            rw [LzSt.bind_bound hw hu hP.made] at hc
            rcases List.mem_cons.1 hc with rfl | hc
            · exact ⟨h3, h4⟩
            · exact hP.apart b hb'' c hc
          made := LzSt.bind_made hw hu hP.made }
      every := fun v hv => by
        obtain ⟨hvu, hv'⟩ := LzSt.mem_bind_wait.1 hv
        have hvw : v ≠ w := fun e => hwn (e ▸ hv)
        rw [hfix v hvw hvu] at hv'
        obtain ⟨u', hu'⟩ := hat.every v hv'
        exact ⟨u', (hmem' _).2 ⟨fun e => hvw (congrArg Prod.fst e), hu'⟩⟩
      preFst := List.Nodup.sublist (hsubl.map _) hat.preFst
      rest := by
        obtain ⟨r₀, ph, hj1, hbj, hj2⟩ := hPool.rest
        refine ⟨?_, ?_, ?_, FinPerm.swap w u • r₀, FinPerm.swap w u • ph,
          NomSepAlg.join_smul _ hj1, ?_, ?_⟩
        · rw [hPool.pool, ← hpool']
        · rw [hPool.tok, ← hpool']
        · rw [hPool.out, ← hpool']
        · have h := BigJoin.smul (FinPerm.swap w u) (φ := FinPerm.swap w u)
            (FinPerm.injective _)
            (f' := fun a => (((x.bind w u).pool.th.val a).map fun e => e.2.part).getD emp)
            (fun a => by
              show (((FinPerm.swap w u • x.pool.th).val (FinPerm.swap w u a)).map
                fun e => e.2.part).getD emp = _
              rw [FMap.smul_val_apply]
              cases x.pool.th.val a with
              | none => exact (NomSepAlg.smul_emp _).symm
              | some e =>
                obtain ⟨Q, e⟩ := e
                cases e with
                | running => exact (NomSepAlg.smul_emp _).symm
                | stopped p => rfl) hbj
          convert h using 2
          rw [hthd, hpriv]
          refine (Eq.trans (Finset.image_congr (g := id) fun a ha => ?_) Finset.image_id).symm
          have ha' := (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).1
          exact hfix a (hth a ha').1 (hth a ha').2
        · rw [hρ, mul_smul, mul_smul] at hj2
          exact hj2
      tbl := by
        refine ⟨fun ℓ => ?_, fun a => ?_⟩
        · have h := hTbl.lk ℓ
          rw [hρ, mul_smul] at h
          rw [hpriv, hparkL]
          exact h
        · have h := hTbl.th a
          rw [hρ, mul_smul] at h
          rw [hpriv, hparkT]
          exact h
      restTbl := hat.restTbl
      prodR := hat.prodR
      phase := by
        refine Or.inr ⟨hrp, hro, ?_⟩
        have h := BackInv.bind_one (M := M) (F := F) H.back.ownEq hI hw hun huD
        rw [proof_fbd_noFree_bind] at h
        exact h
      libFree := by rw [hyenv]; exact hat.libFree
      tkFree := by rw [htkn, hyenv]; exact hat.tkFree
      gFree := by rw [hyenv]; exact hat.gFree
      keyFree := by
        rw [hyenv]
        refine Finset.disjoint_left.2 fun a ha hf => ?_
        have hfa := hfixF a hf
        have hmapm : ∀ A : Finset 𝔸, a ∈ A.map (FinPerm.swap w u).toEmbedding → a ∈ A :=
          fun A h => by rw [FinPerm.mem_map, hβinv, hfa] at h; exact h
        have hE : a ∈ (x.bind w u).pool.pool.dom → a ∈ x.pool.pool.dom := hmapm _
        have hO : a ∈ (x.bind w u).pool.out.dom → a ∈ x.pool.out.dom := hmapm _
        have hPv : a ∈ (x.bind w u).priv → a ∈ x.priv := hmapm _
        refine Finset.disjoint_left.1 hat.keyFree ?_ hf
        simp only [Finset.mem_union] at ha ⊢
        tauto
      slotFree := by
        rw [hyenv]
        intro i hi
        rw [proof_fbd_tkn_part hsh2]
        exact hat.slotFree i hi
      privTk := by rw [hyenv, hpriv]; exact hat.privTk
      freeSeen := by
        rw [hyenv]
        intro a ha
        show a ∈ x.seen.map _
        rw [FinPerm.mem_map, hβinv, hfixF a ha]
        exact hat.freeSeen ha
      freeWait := by rw [hyenv]; exact hat.freeWait.mono_right hwsub
      pcFreeL := by rw [hyenv]; exact hat.pcFreeL
      slotPriv := by
        rw [hpriv]
        intro i hi
        rw [proof_fbd_tkn_part hsh2]
        exact hat.slotPriv i hi
      privLk := by rw [hpriv]; exact hat.privLk
      privTh := by rw [hpriv, hpdd]; exact hat.privTh
      cpHeld := fun ℓ R h hℓ R' e hσ => by
        rw [hpriv] at hℓ
        have hd : ℓ ∈ x.pool.lk.dom := by rw [← hlkd]; exact FMap.mem_dom_of_eq_some h
        have hfℓ := hfix ℓ (hlk ℓ hd).1 (hlk ℓ hd).2
        have h' : ((x.pool.lk.val ℓ).map fun b => FinPerm.swap w u • b) = some (R, .held) := by
          rw [← FMap.smul_val_of_fix hfℓ]
          exact h
        obtain ⟨⟨R₀, e₀⟩, h0, he⟩ := Option.map_eq_some_iff.1 h'
        cases e₀ with
        | free r₀ => simp [Prod.smul_mk] at he
        | held =>
          simp only [Prod.smul_mk, Prod.mk.injEq] at he
          have hR := hat.cpHeld ℓ R₀ h0 hℓ R' e hσ
          subst hR
          rw [← he.1, hfml R' (Tbl.supports_lk hσT hσ).2.1 (Tbl.supports_lk hxT h0).2.1]
      thPriv := by rw [hthd, hpriv]; exact hat.thPriv
      cpShare := fun ℓ R r h1 h2 =>
        shA_smul (FinPerm.swap w u) ((Env.liberal M sem E F).part (x.bind w u).env) hat.cpShare
          ℓ R r h1 h2
      loose := by
        rw [hpriv]
        exact Loose.env_snd hat.loose hsh2
      knownL := by
        have hxD : Supports (↑Dl : Set 𝔸) x := fun π hπ =>
          Sum.inl_injective (hat.knownL.state π hπ)
        have hwD : w ∈ Dl := LzSt.seen_subset hxD hwseen
        exact ⟨hat.knownL.env, hat.knownL.pool, fun π hπ =>
          congrArg Sum.inl (LzSt.supports_bind (E := Env.liberal M sem E F) hxD hwD huD π hπ)⟩
      knownR := hat.knownR
      fitL := by
        have hπ : ∀ a ∈ own (shown x).1, FinPerm.swap w u a = a := fun a ha => by
          have ha' : a ∈ own x.prod.1 := ha
          have h1 : supp (𝔸 := 𝔸) x.prod.1 ⊆ s₀ :=
            supports_iff_supp.1 (fun π hπ => congrArg Prod.fst (hs₀prod π hπ))
          exact hfix a (hdw hI.noOwn ha') (hnu (h1 (H.back.ownSupp _ ha')))
        have hF := Fits.valSwap H.back.w1 H.back.valSwap hat.fitL (FinPerm.swap w u) hπ
        have e0 : (shown (x.bind w u)) = FinPerm.swap w u • (shown x) := LzSt.shown_smul _ x
        have e : (shown (x.bind w u)) = (FinPerm.swap w u • (shown x).1, (shown x).2) := by
          rw [← hsh2, e0]
          rfl
        rw [e]
        exact hF
      fitR := hat.fitR }

end

end SSA.V76b54c82.SC.Pool
