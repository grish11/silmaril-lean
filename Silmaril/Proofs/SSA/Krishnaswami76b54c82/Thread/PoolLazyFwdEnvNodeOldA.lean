module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvNodeOld.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvNodeOldA.Defs

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdEnvNodeOldA
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.Named.liberal Env.liberal LbThr LibSt)
open _root_.SSA.V0ec8184a.SC.Pool (lib_part_smul)
open _root_.SSA.V15c66f83.SC.Pool (RoundPool.out_empty supports_noFree)
open _root_.SSA.V292a0645.SC.Pool (supports_lzOf)
open _root_.SSA.V2a3fbcd1.SC.Pool (BackPool LzSt LzSt.seen_subset)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn LzSt.noFree)
open _root_.SSA.Ve2a996fe.SC.Pool (BackInv Env.lazyOf Env.rest)
open _root_.SSA.Vf0941925.SC.Pool (feo_lbThr_noFree feo_lbThr_pool)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]

theorem proof_fon_new_made {𝔸 : Type u} [DecidableEq 𝔸] {W : Type u} {Fml : Type u}
    (l : SSA.Pool.Lbl 𝔸 W Fml) : l.new ⊆ l.made := by
  cases l <;> first | exact Finset.Subset.refl _ | exact Finset.empty_subset _

theorem proof_fon_given_names (l : SSA.Pool.Lbl 𝔸 W Fml) : l.given ⊆ l.names := by
  cases l <;> (delta Lbl.given; simp [Lbl.names])

theorem proof_fon_lbThr_N {o o' : LibSt 𝔸 S W Fml Y E.Q} {B N : Finset 𝔸} {lab : SSA.Pool.Lbl 𝔸 W Fml}
    (h : LbThr M sem E o B N (.node lab) o') : N ⊆ lab.given := by
  cases h with
  | out hbs hmade _ _ =>
    cases hbs with
    | fork => delta MvLbl.made at hmade; simp [Lbl.made] at hmade
    | stop => exact Finset.empty_subset _
    | stopRest => exact Finset.empty_subset _
    | node _ hn _ =>
      cases hn with
      | newlock => delta MvLbl.made at hmade; simp [Lbl.made] at hmade
      | join => exact Finset.Subset.refl _
      | detach => exact Finset.empty_subset _
      | acquire => exact Finset.Subset.refl _
      | release => exact Finset.empty_subset _
      | destroy => exact Finset.Subset.refl _

theorem BackPool.proof_retbl {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {Z : Type u}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
    {Q : Type u} [MulAction (FinPerm 𝔸) Q] {ρ : FinPerm 𝔸}
    {σ σ₁ : Cfg 𝔸 S W Fml Z} {x : LzSt 𝔸 S W Fml Y Q} {σ' : Cfg 𝔸 S W Fml Y}
    (h : BackPool ρ σ x σ') (hth : x.pool.th.dom ⊆ x.priv) : BackPool ρ σ₁ x σ' := by
  refine ⟨h.pool, h.tok, h.out, ?_⟩
  obtain ⟨r₀, ph, h1, h2, h3⟩ := h.rest
  have e : ∀ σ₂ : Cfg 𝔸 S W Fml Z,
      x.pool.th.dom.filter (fun a => a ∉ x.priv ∧ a ∉ σ₂.th.dom) = ∅ := fun σ₂ =>
    Finset.filter_eq_empty_iff.2 fun a ha h' => h'.1 (hth ha)
  refine ⟨r₀, ph, h1, ?_, h3⟩
  rw [e σ₁]
  rw [e σ] at h2
  exact h2

theorem proof_fonNBAt_of {P : SSA.Pool.Lbl 𝔸 W Fml → Prop} {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {Jr : Zr → Part 𝔸 W Fml → Prop}
    (hL : FonLblOk P M sem E own G Rs F τz d Jr) :
    FonNBAt P M sem E own G Rs F τz d Jr := by
  intro H θ pre gh x D σr σr' q q' B N lab z Dl σl acc hP hat hfit hm hq hlb hacc hMv hF hB
    hck hgv hne hfr
  obtain ⟨hlab1, hlab2⟩ := hL H θ pre gh x D σr σr' q q' B N lab z Dl σl acc hP hat hfit hm hq
    hlb hacc hMv hF hB hck hgv hne hfr
  refine ⟨hlab1, fun hpb => ?_⟩
  obtain ⟨p', Tl', hprodL, hMl, hFl', htbl, hT⟩ := hlab2 hpb
  have hW := H.back.w1
  have hsem := H.back.semEq
  have hNE := H.back.named
  have libN : (Env.liberal M sem E F).Named G :=
    Env.Named.liberal hW H.back.pers H.back.equiv H.back.noInv hsem hNE H.fEq
  have hB0 : B = ∅ := fon_lbThr_B hlb
  subst hB0
  have hNg : N ⊆ lab.given := proof_fon_lbThr_N hlb

  have hsys : (sys M sem (Env.goOn M sem E F d)).move (D, σr, q) acc
      (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') :=
    EMove.mk hfit (Or.inr ⟨.node lab, LRel.node lab, hm⟩) hMv hF hB
  have hK' := Known.move hat.knownR hsys
  obtain ⟨ρ, g, o⟩ := q
  obtain ⟨ρ', g', o'⟩ := q'
  simp only at hq
  subst ρ'
  simp only at hlb hacc hfr hMv hF hne hfit hK' hprodL htbl hT
  have hro := hat.restOut
  simp only at hro
  have hm0 := hm
  cases hm with
  | env _ _ hok hprod =>

  rcases hat.phase with ⟨hp0, -⟩ | ⟨-, hσo, hI⟩
  · exact absurd hp0 hne

  cases hMv with
  | node hEA hnewR =>
  rename_i T'

  obtain ⟨s, hsD, hsσ, hsq, hsθ⟩ := hat.names
  have hGD : G ⊆ D := hat.gKnown
  have hxS : Supports (↑Dl : Set 𝔸) x := supports_lzOf
    (Q := LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) hat.knownL.state
  have hGDl : G ⊆ Dl := hI.seenG.trans (LzSt.seen_subset (supports_noFree hxS))
  obtain ⟨zl, hzl⟩ := hat.fitL
  have hxo : θ • o = x.env := hat.env.symm
  set N' : Finset 𝔸 := N.map θ.toEmbedding with hN'
  have hpart : ∀ q : (Env.liberal M sem E F).Q,
      (Env.liberal M sem E F).part (θ • q) = θ • (Env.liberal M sem E F).part q :=
    fun q => lib_part_smul θ q

  have hlb' : LbThr M sem E x.env ∅ N' (MvLbl.node (θ • lab) : MvLbl 𝔸 W Fml Y) (θ • o') := by
    have h := hlb.smul H.back.equiv hsem hNE hat.fixG
    rw [Finset.map_empty, MvLbl.smul_node] at h
    erw [hxo] at h
    exact h
  have hacc' : acc = true → F x.env.env := by
    rw [hat.env]; exact fun h => H.fEq θ hat.fixG _ (hacc h)
  have hfr' : (θ • o').free = x.env.free := by
    rw [← hxo]
    show o'.free.map θ.toEmbedding = o.free.map θ.toEmbedding
    rw [hfr]
  have hok' : MvOk sem ((Env.liberal M sem E F).part x.env) (MvLbl.node (θ • lab) : MvLbl 𝔸 W Fml Y)
      ((Env.liberal M sem E F).part (θ • o')) := by
    rw [← hxo, hpart, hpart, ← MvLbl.smul_node]
    exact hok.smul hsem θ
  set lbl : MvLbl 𝔸 W Fml Z := θ • (MvLbl.node lab : MvLbl 𝔸 W Fml Z) with hlbl
  have hlbl' : lbl = MvLbl.node (θ • lab) := MvLbl.smul_node θ lab
  set l₀ : MvLbl 𝔸 W Fml Y := MvLbl.node (θ • lab) with hl₀
  have hll : LRel NoRes lbl l₀ := by rw [hlbl']; exact LRel.node (θ • lab)
  have hnames_eq : lbl.names = l₀.names := by rw [hlbl']; rfl
  have hgiven_eq : lbl.given = l₀.given := by rw [hlbl']; rfl

  set x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q) :=
    ⟨x.pool, p', θ • o', x.wait, x.priv, x.bound, x.seen ∪ ∅ ∪ lbl.names, x.park⟩ with hx₁
  have hmd : l₀.made = ∅ := hlb'.made_eq
  have hnewL : ∀ l', l₀ = .node l' → Disjoint l'.new (x.pool.pool.dom ∪ x.pool.out.dom) := by
    intro l' hl'
    have e : (MvLbl.node l' : MvLbl 𝔸 W Fml Y).made = ∅ := hl' ▸ hmd
    have e' : l'.new = ∅ := Finset.subset_empty.1 ((proof_fon_new_made l').trans
      (Finset.subset_empty.2 e))
    rw [e']; exact Finset.disjoint_empty_left _
  have hlw : Disjoint lbl.names x.wait := hlab1.2
  have hN'g : N' ⊆ lbl.names := by
    rw [hnames_eq, hl₀]
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hb
    have h1 : θ a ∈ (θ • (MvLbl.node lab : MvLbl 𝔸 W Fml Y)).given := by
      rw [MvLbl.given_smul]; exact Finset.mem_map_of_mem _ (hNg ha)
    rw [MvLbl.smul_node] at h1
    exact proof_fon_given_names _ h1
  have hrm : (Env.rest M sem (Env.liberal M sem E F) G (fun q : LibSt 𝔸 S W Fml Y E.Q => q.free) Rs
      fun x => F x.env).move x ∅ N' lbl acc x₁ := by
    refine ⟨Or.inr (Or.inr ⟨l₀, hll, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩), hlw, hlw,
      hN'g.trans Finset.subset_union_right, hT.stop⟩
    exact BsEnv.env (Or.inl ⟨hlb', hacc'⟩) hnewL hok' hprodL
  have hzlD : supp (𝔸 := 𝔸) zl.1 ⊆ Dl := Known.supp_whole hat.knownL hzl
  have hd : Disjoint (∅ : Finset 𝔸) (Dl ∪ supp (𝔸 := 𝔸) zl.1) := Finset.disjoint_empty_left _
  have hmove : (sys M sem (Env.lazyOf M sem E G Rs F)).move (Dl, σl, Sum.inl x) acc
      (Dl ∪ N' ∪ supp (𝔸 := 𝔸) zl.1, σl.withTbl Tl', Sum.inl x₁) :=
    EMove.mk hzl hrm hMl hFl' hd

  have hDσ : Supports (↑Dl : Set 𝔸) σl := hat.knownL.pool
  have hDx : Supports (↑Dl : Set 𝔸) (LzSt.noFree x) := supports_noFree hxS
  have hσlo : σl.out = FMap.empty := (RoundPool.out_empty hat.round) hσo
  have hfr0 : (θ • o').free = (x.env).free := hfr'
  have hlb0 : LbThr M sem E (LzSt.noFree x).env ∅ N' l₀ (SSA.Vc314fd3e.SC.Pool.LzSt.noFree x₁).env :=
    feo_lbThr_noFree hlb' hfr0
  have hI' : BackInv (Q := E.Q) sem own G gh (Dl ∪ N' ∪ supp (𝔸 := 𝔸) zl.1) (σl.withTbl Tl')
      (SSA.Vc314fd3e.SC.Pool.LzSt.noFree x₁) ((Env.liberal M sem E F).part x₁.env) (E.part x₁.env.env) :=
    backInv_env_thr (F := F) (y := (LzSt.noFree x)) (x₁ := (SSA.Vc314fd3e.SC.Pool.LzSt.noFree x₁)) H.back (l := lbl)
      hll hlb0 hnewL hok' hprodL
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hI hDσ hDx hzl hlw hlw hMl hd hσlo hσlo rfl rfl

  have hgs : lab.given ⊆ s := by
    cases hEA with
    | fork _ _ _ _ => exact Finset.empty_subset _
    | stop _ _ _ _ _ _ => exact Finset.empty_subset _
    | gone _ _ _ _ _ _ => exact Finset.empty_subset _
    | node _ hact => exact hact.given_subset (Cfg.supports_tbl hsσ)
  have hqs : Supports (↑(s ∪ G) : Set 𝔸) ((ρ, g, o) : (Env.goOn M sem E F d).Q) :=
    hsq.mono (Finset.coe_subset.2 Finset.subset_union_left)
  obtain ⟨hq'S, hlabS⟩ := BsEnv.made libN Finset.subset_union_right hqs hm0
  have hsub3 : s ∪ G ∪ ∅ ∪ (MvLbl.node lab : MvLbl 𝔸 W Fml Y).given ⊆ s ∪ G ∪ N := by
    intro a ha
    simp only [Finset.mem_union, Finset.notMem_empty, or_false] at ha ⊢
    rcases ha with (ha | ha) | ha
    · exact Or.inl (Or.inl ha)
    · exact Or.inl (Or.inr ha)
    · exact Or.inl (Or.inl (hgs ha))
  have hstS : Supports (↑(s ∪ G ∪ N) : Set 𝔸) ((ρ, g', o') : (Env.goOn M sem E F d).Q) :=
    hq'S.mono (Finset.coe_subset.2 hsub3)
  have hlabN : lab.names ⊆ s ∪ G ∪ N :=
    (MvLbl.supports_iff.1 (hlabS.mono (Finset.coe_subset.2 hsub3)) : _)
  have hsσ' : Supports (↑(s ∪ G ∪ N) : Set 𝔸) σr :=
    hsσ.mono (Finset.coe_subset.2 (Finset.subset_union_left.trans Finset.subset_union_left))
  have hσ'S : Supports (↑(s ∪ G ∪ N) : Set 𝔸) (σr.withTbl T') := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := Cfg.supports_iff.1 hsσ'
    exact Cfg.supports_iff.2 ⟨hEA.supports_tbl h1 hlabN, h2, h3, h4, h5⟩
  have hs'D : s ∪ G ∪ N ⊆ D ∪ N ∪ supp (𝔸 := 𝔸) z.1 := by
    intro a ha
    simp only [Finset.mem_union] at ha ⊢
    rcases ha with (ha | ha) | ha
    · exact Or.inl (Or.inl (hsD ha))
    · exact Or.inl (Or.inl (hGD ha))
    · exact Or.inl (Or.inr ha)

  obtain ⟨s₁, hs₁p, hs₁e, hs₁f⟩ := hat.libFree
  obtain ⟨hp1, he1⟩ := feo_lbThr_pool hW H.back.pers H.back.noInv hlb' hfr' hs₁p
  have hgl₀ : l₀.given = (θ • (MvLbl.node lab : MvLbl 𝔸 W Fml Zr)).given := by
    rw [hl₀, MvLbl.smul_node]; rfl

  obtain ⟨s0, hGs0, hs0x, hs0seen, -⟩ := hI.libFix
  obtain ⟨-, hl0S⟩ := hlb0.made hW H.back.pers H.back.noInv hNE hGs0 hs0x
  have hl0n : l₀.names ⊆ s0 ∪ ∅ ∪ l₀.given := MvLbl.supports_iff.1 hl0S
  have hfx : x₁.env.free = x.env.free := hfr'
  have hlibE : Supports (↑(s₁ ∪ ∅ ∪ l₀.given) : Set 𝔸) x₁.env.env := by
    erw [he1]
    exact hs₁e.mono (Finset.coe_subset.2 (Finset.subset_union_left.trans Finset.subset_union_left))
  have hlibD : Disjoint (s₁ ∪ ∅ ∪ l₀.given) x₁.env.free := by
    rw [hfx]
    refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2
      ⟨hs₁f, Finset.disjoint_empty_left _⟩, ?_⟩
    rw [hgl₀]; exact hgv
  have hrest := BackPool.proof_retbl hat.rest (σ₁ := σl.withTbl Tl') hat.thPriv
  refine ⟨x₁, σl.withTbl Tl', zl, hzl, hrm, hMl, hFl', ?_⟩
  exact
    { fixG := hat.fixG
      names := ⟨s ∪ G ∪ N, hs'D, hσ'S, hstS, by
        intro a ha
        simp only [Finset.mem_union] at ha ⊢
        rcases ha with (ha | ha) | ha
        · exact Or.inl (Or.inl (hsθ a ha))
        · exact Or.inl (Or.inl (by rw [hat.fixG a ha]; exact hGDl ha))
        · exact Or.inl (Or.inr (Finset.mem_map_of_mem _ ha))⟩
      restOut := hro
      gKnown := hGD.trans (Finset.subset_union_left.trans Finset.subset_union_left)
      st := rfl
      env := rfl
      round := ⟨hat.round.pool, hat.round.out, hat.round.tok, hat.round.rest⟩
      proph := ⟨hat.proph.wait, fun b hb => by
          show b.2 ∉ x.seen ∪ ∅ ∪ lbl.names
          simp only [Finset.mem_union, Finset.notMem_empty, or_false, not_or]
          refine ⟨hat.proph.seen b hb, fun hn => ?_⟩
          rw [hnames_eq] at hn
          rcases Finset.mem_union.1 (hl0n hn) with h0 | h0
          · rcases Finset.mem_union.1 h0 with h0 | h0
            · exact hat.proph.seen b hb (hs0seen h0)
            · exact absurd h0 (Finset.notMem_empty _)
          · exact hpb b hb (by rw [hgiven_eq]; exact h0),
        hat.proph.nodup, hat.proph.apart, hat.proph.made⟩
      every := hat.every
      preFst := hat.preFst
      rest := ⟨hrest.pool, hrest.tok, hrest.out, hrest.rest⟩
      tbl := ⟨htbl.lk, htbl.th⟩
      restTbl := hat.restTbl
      thPriv := hat.thPriv
      cpShare := cpShare_env hat.cpShare
      loose := Loose.move hMl hzl hFl' hat.loose
      prodR := hprod
      phase := Or.inr ⟨hne, hσo, hI'⟩
      libFree := ⟨s₁ ∪ ∅ ∪ l₀.given, hp1, hlibE, hlibD⟩
      tkFree := by rw [hfx]; exact hT.tkFree
      gFree := by rw [hfx]; exact hat.gFree
      keyFree := by
        rw [hfx]
        have h0 := hat.keyFree
        have h1 := hT.keyTbl
        simp only [Finset.disjoint_union_left] at h0 h1 ⊢
        exact ⟨⟨⟨⟨⟨⟨h0.1.1.1.1.1.1, h0.1.1.1.1.1.2⟩, h1.1⟩, h1.2⟩, h0.1.1.2⟩, h0.1.2⟩, h0.2⟩
      slotFree := by rw [hfx]; exact hT.slotFree
      slotPriv := hT.slotPriv
      privLk := hT.privLk
      privTh := hT.privTh
      cpHeld := hT.cpHeld
      privTk := hT.privTk
      freeSeen := by
        rw [hfx]; exact hat.freeSeen.trans (Finset.subset_union_left.trans Finset.subset_union_left)
      freeWait := by rw [hfx]; exact hat.freeWait
      pcFreeL := fun _ => by rw [hfx]; exact hat.pcFreeL hne
      knownL := Known.move hat.knownL hmove
      knownR := hK'
      fitL := hFl'
      fitR := hF }

end

end SSA.V76b54c82.SC.Pool
