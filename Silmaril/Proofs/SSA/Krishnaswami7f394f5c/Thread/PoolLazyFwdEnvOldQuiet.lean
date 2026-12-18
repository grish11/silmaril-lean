module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvHeapEx.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdEnvCut.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdEnvOldQuiet
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.Named.liberal Env.liberal LibSt LibSt.supports_iff markHeld stripTok)
open _root_.SSA.V15c66f83.SC.Pool (RoundPool.out_empty supports_noFree tkn_congr)
open _root_.SSA.V292a0645.SC.Pool (supports_lzOf)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt LzSt.seen_subset bdPerm bdPerm_apply_of lib_part_supports tkn)
open _root_.SSA.V76b54c82.SC.Pool (PreLink.refl backInv_env_thr fwdHeapEx)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn LibSt.noFree LzSt.noFree)
open _root_.SSA.Ve2a996fe.SC.Pool (BackInv Env.lazyOf Env.rest)
open _root_.SSA.Vf0941925.SC.Pool (feo_lbThr_least feo_lbThr_noFree feo_lbThr_pool)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_feoAfterQuietOk (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FeoAfterAt (fun l₀ => l₀ = .quiet) M sem E own G Rs F τz d Jr := by
  intro H θ pre gh x D σr σr' q q' B N lb l₀ z l acc hl0 hat hfit hl hm hq1 hlb hacc hMv hF hB
    _hck _hgv _hJ _ho _hp _ho' hne hfree
  subst hl0
  cases hl
  have hW := H.back.w1
  have hsem := H.back.semEq
  have hNE := H.back.named
  have libN : (Env.liberal M sem E F).Named G :=
    Env.Named.liberal hW H.back.pers H.back.equiv H.back.noInv hsem hNE H.fEq

  have hsys : (sys M sem (Env.goOn M sem E F d)).move (D, σr, q) acc
      (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') :=
    EMove.mk hfit (Or.inr ⟨.quiet, LRel.quiet, hm⟩) hMv hF hB
  have hK' := Known.move hat.knownR hsys
  obtain ⟨ρ, g, o⟩ := q
  obtain ⟨ρ', g', o'⟩ := q'
  simp only at hq1 hlb hacc hfree hMv hF hne hfit hK'
  obtain ⟨Dl, σ, ql⟩ := l
  have hql : ql = Sum.inl x := hat.st
  subst hql

  cases hMv with
  | quiet hgq =>
  have hro := hat.restOut
  simp only at hro
  have hg0 := hat.prodR
  simp only at hg0
  have hm0 := hm
  cases hm with
  | @take _ _ _ _ _ _ _ s _ _ _ _ hout _ _ _ =>
    have h1 := congrArg (fun σ : Cfg 𝔸 S W Fml Y => σ.out.val s) hq1
    simp only [Cfg.dropTok, Cfg.dropOut, FMap.val_erase_self, hout] at h1
    exact absurd h1 (by simp)
  | env _ _ hok hprod =>
  clear hq1

  rcases hat.phase with ⟨hp0, -⟩ | ⟨-, hσo, hI⟩
  · exact absurd hp0 hne

  obtain ⟨s, hsD, hsσ, hsq, hsθ⟩ := hat.names
  have hso : Supports (↑s : Set 𝔸) o :=
    fun π hπ => congrArg (fun q : (Env.goOn M sem E F d).Q => q.2.2) (hsq π hπ)
  have hsρ : Supports (↑s : Set 𝔸) ρ :=
    fun π hπ => congrArg (fun q : (Env.goOn M sem E F d).Q => q.1) (hsq π hπ)
  have hGD : G ⊆ D := hat.gKnown
  have hGDl : G ⊆ Dl := hI.seenG.trans
    (LzSt.seen_subset (supports_noFree (supports_lzOf
      (Q := LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) hat.knownL.state)))
  obtain ⟨zl, hzl⟩ := hat.fitL

  set V : Finset 𝔸 := Dl ∪ supp (𝔸 := 𝔸) zl.1 ∪ x.env.free ∪ (pre.map Prod.snd).toFinset ∪
    (pre.map Prod.fst).toFinset with hV
  have hFi : ((↑V : Set 𝔸)ᶜ).Infinite := (Finset.finite_toSet V).infinite_compl
  set A : Finset 𝔸 := D.filter fun a => θ a ∈ Dl with hA
  obtain ⟨θ', hθ'A, hθ'B⟩ := Sys.exists_perm_into θ A N hFi
  have hBA : ∀ a ∈ B, a ∉ A := fun a ha hA' =>
    Finset.disjoint_left.1 hB ha (Finset.mem_union_left _ (Finset.mem_filter.1 hA').1)
  have hBN : B ⊆ N := hlb.known hW
  have hNV : Disjoint (B.map θ'.toEmbedding) V := by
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
  have hθ'ρ : θ' • ρ = θ • ρ := hsρ.smul_eq_of_eqOn hθ's
  have hxo : θ' • o = x.env := (hso.smul_eq_of_eqOn hθ's).trans hat.env.symm
  set N' : Finset 𝔸 := B.map θ'.toEmbedding with hN'
  have hpart : ∀ q : (Env.liberal M sem E F).Q,
      (Env.liberal M sem E F).part (θ' • q) = θ' • (Env.liberal M sem E F).part q :=
    libN.part θ' hθ'G

  have hfr : (θ' • o').free = x.env.free := by
    rw [← hxo]
    show o'.free.map θ'.toEmbedding = o.free.map θ'.toEmbedding
    rw [hfree]
  have hlb' := hlb.smul H.back.equiv hsem hNE hθ'G
  rw [MvLbl.smul_quiet] at hlb'
  erw [hxo] at hlb'
  obtain ⟨s0, hGs0, hs0, hs0seen, hs0w⟩ := hI.libFix
  obtain ⟨hs0p, -, -, -, -⟩ := LibSt.supports_iff.1 hs0
  have hsn : Supports (↑x.seen : Set 𝔸) x.env.pool := hs0p.mono (Finset.coe_subset.2 hs0seen)
  obtain ⟨N₁, hN₁, hlb₁⟩ := feo_lbThr_least hW H.back.pers H.back.noInv hlb' hfr hsn
  have hlbN := feo_lbThr_noFree hlb₁ hfr
  have hacc' : acc = true → F x.env.env := by
    rw [← hxo]; exact fun h => H.fEq θ' hθ'G _ (hacc h)
  have htok' : ((Env.liberal M sem E F).part (θ' • o')).2 = ((Env.liberal M sem E F).part x.env).2 := by
    rw [← hxo, hpart, hpart, Prod.smul_snd, Prod.smul_snd]
    exact congrArg (θ' • ·) hok
  have hok' : MvOk sem ((Env.liberal M sem E F).part x.env) (.quiet : MvLbl 𝔸 W Fml Y)
      ((Env.liberal M sem E F).part (θ' • o')) := htok'

  obtain ⟨hs0', -⟩ := libN.made s0 (LibSt.noFree x.env) N' N₁ .quiet false (LibSt.noFree (θ' • o')) hGs0 hs0
    (Or.inl ⟨hlbN, fun h => by cases h⟩)
  set s' : Finset 𝔸 := s0 ∪ N' ∪ (MvLbl.quiet : MvLbl 𝔸 W Fml Y).given with hs'
  have hs'L : Supports (↑s' : Set 𝔸) ((Env.liberal M sem E F).part (θ' • o')) :=
    lib_part_supports (o := (LibSt.noFree (θ' • o'))) hs0'
  have hs'fix : ∀ a ∈ s', bdPerm pre a = a := by
    intro a ha
    rw [hs'] at ha; delta MvLbl.given at ha; simp only [Finset.union_empty, Finset.mem_union] at ha
    rcases ha with ha | ha
    · exact hat.proph.fix (hs0seen ha) (Finset.disjoint_left.1 hs0w ha)
    · have haV : a ∉ V := Finset.disjoint_left.1 hNV ha
      refine bdPerm_apply_of (fun b hb hba => haV ?_) (fun b hb hba => haV ?_)
      · rw [hV, ← hba]
        exact Finset.mem_union_right _ (List.mem_toFinset.2 (List.mem_map_of_mem hb))
      · rw [hV, ← hba]
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (List.mem_toFinset.2 (List.mem_map_of_mem hb)))
  have hga : BigJoin ((θ • ρ).part ((Env.liberal M sem E F).part (θ' • o'))) (θ • ρ).slots
      (θ' • g') := by
    have h := Cfg.prod_smul θ' hprod
    rwa [← Cfg.slots_smul, hθ'ρ, ← hpart] at h
  obtain ⟨za, hza⟩ := hF
  have hfa : FitsAt sem (θ • σr) (θ' • g') (θ' • za) := by
    have h := FitsAt.smul hsem θ' hza
    rwa [hθ'σ] at h
  have hnil : (θ • ρ).toTbl = Tbl.nil := by
    rw [Cfg.smul_toTbl, hat.restTbl, Tbl.smul_nil]
  obtain ⟨p', hprodL, hp'2, zl', -, hzl'⟩ := fwdHeapEx H.back hat.proph hat.rest hat.tbl hnil hI
    hat.round htok' hs'L hs'fix hga hfa hzl

  set x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q) :=
    ⟨x.pool, p', θ' • o', x.wait, x.priv, x.bound,
      x.seen ∪ N' ∪ (MvLbl.quiet : MvLbl 𝔸 W Fml Z).names, x.park⟩ with hx'
  have hsh : (shown x') = (shown { x with prod := p' }) := rfl
  have hsh2 : (shown x').2 = (shown x).2 := by
    show (markHeld _ (stripTok x.priv p')).2 = (markHeld _ (stripTok x.priv x.prod)).2
    simp only [markHeld, stripTok, hp'2]
    rfl
  have hd : Disjoint N' (Dl ∪ supp (𝔸 := 𝔸) zl.1) :=
    hNV.mono_right (Finset.subset_union_left.trans (Finset.subset_union_left.trans
      Finset.subset_union_left))

  have hmove : (sys M sem (Env.lazyOf M sem E G Rs F)).move (Dl, σ, Sum.inl x) acc
      (Dl ∪ N₁ ∪ supp (𝔸 := 𝔸) zl.1, σ, Sum.inl x') := by
    refine EMove.mk (l := (.quiet : MvLbl 𝔸 W Fml Z)) hzl ?_ (Move.quiet hsh2) ⟨zl', hzl'⟩ hd
    show (SSA.Ve2a996fe.SC.Pool.Env.rest M sem (Env.liberal M sem E F) G (fun q : LibSt 𝔸 S W Fml Y E.Q => q.free) Rs
      fun x => F x.env).move x N' N₁ .quiet acc x'
    refine ⟨Or.inr (Or.inr ⟨.quiet, LRel.quiet, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩),
      Finset.disjoint_empty_left _, Finset.disjoint_empty_left _, hN₁, fun a p h => by cases h⟩
    exact BsEnv.env (Or.inl ⟨hlb₁, hacc'⟩) (fun l' h => by cases h) hok' hprodL

  have hqs : Supports (↑(s ∪ G) : Set 𝔸) ((ρ, g, o) : (Env.goOn M sem E F d).Q) :=
    hsq.mono (Finset.coe_subset.2 Finset.subset_union_left)
  obtain ⟨hq'S, -⟩ := BsEnv.made libN Finset.subset_union_right hqs hm0
  have hstS : Supports (↑(s ∪ G ∪ B) : Set 𝔸) ((ρ, g', o') : (Env.goOn M sem E F d).Q) :=
    hq'S.mono (Finset.coe_subset.2 (by delta MvLbl.given; simp))
  have hs'D : s ∪ G ∪ B ⊆ D ∪ N ∪ supp (𝔸 := 𝔸) z.1 := by
    intro a ha
    simp only [Finset.mem_union] at ha ⊢
    rcases ha with (ha | ha) | ha
    · exact Or.inl (Or.inl (hsD ha))
    · exact Or.inl (Or.inl (hGD ha))
    · exact Or.inl (Or.inr (hBN ha))
  have hB'N₁ : N' ⊆ N₁ := hlb₁.known hW

  have hDσ : Supports (↑Dl : Set 𝔸) σ := hat.knownL.pool
  have hDx : Supports (↑Dl : Set 𝔸) (LzSt.noFree x) :=
    supports_noFree (supports_lzOf (Q := LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
      hat.knownL.state)
  have hσlo : σ.out = FMap.empty := (RoundPool.out_empty hat.round) hσo
  have hI' : BackInv (Q := E.Q) sem own G gh (Dl ∪ N₁ ∪ supp (𝔸 := 𝔸) zl.1) σ (LzSt.noFree x')
      ((Env.liberal M sem E F).part x'.env) (E.part x'.env.env) :=
    backInv_env_thr (F := F) (y := (LzSt.noFree x)) (x₁ := (LzSt.noFree x')) H.back (l := (.quiet : MvLbl 𝔸 W Fml Z))
      LRel.quiet hlbN (fun l' h => by cases h) hok' hprodL
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hI hDσ hDx hzl (Finset.disjoint_empty_left _)
      (Finset.disjoint_empty_left _) (Move.quiet hsh2) hd hσlo hσlo rfl rfl

  obtain ⟨s₁, hs₁p, hs₁e, hs₁f⟩ := hat.libFree
  obtain ⟨hp1, he1⟩ := feo_lbThr_pool hW H.back.pers H.back.noInv hlb₁ hfr hs₁p
  have hX : Disjoint (s₁ ∪ N' ∪ (MvLbl.quiet : MvLbl 𝔸 W Fml Y).given) (θ' • o').free := by
    rw [hfr]
    refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2
      ⟨hs₁f, ?_⟩, Finset.disjoint_empty_left _⟩
    exact hNV.mono_right (show x.env.free ⊆ V from
      Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left))

  have hpart_snd : ∀ i, (σ.part (shown x') i).2 = (σ.part (shown x) i).2 := by
    intro i
    cases i with
    | env => exact hsh2
    | _ => rfl
  have hfx : x'.env.free = x.env.free := hfr
  refine ⟨θ', pre, gh, x', _, _, hmove, LzStepTo.quiet rfl hsh2, Relation.ReflTransGen.refl,
    fun a ha hθa => hθ'A a (Finset.mem_filter.2 ⟨ha, hθa⟩), ?_,
    MvRec.of_own PreLink.refl (Finset.Subset.refl _) (fun a ha => Or.inl ha)
      (fun m e h => h) (fun m e h => h)⟩
  exact
    { fixG := hθ'G
      names := ⟨s ∪ G ∪ B, hs'D, hsσ.mono (Finset.coe_subset.2
          (Finset.subset_union_left.trans Finset.subset_union_left)), hstS, by
        intro a ha
        simp only [Finset.mem_union] at ha ⊢
        rcases ha with (ha | ha) | ha
        · exact Or.inl (Or.inl (by rw [hθ'A a (hsA a ha)]; exact hsθ a ha))
        · exact Or.inl (Or.inl (by rw [hθ'G a ha]; exact hGDl ha))
        · exact Or.inl (Or.inr (hB'N₁ (Finset.mem_map_of_mem _ ha)))⟩
      restOut := hro
      gKnown := hGD.trans (Finset.subset_union_left.trans Finset.subset_union_left)
      st := rfl
      env := rfl
      round := by rw [hθ'σ]; exact hat.round
      proph := ⟨hat.proph.wait, fun b hb => by
          show b.2 ∉ x.seen ∪ N' ∪ (MvLbl.quiet : MvLbl 𝔸 W Fml Z).names
          simp only [Finset.mem_union, not_or]
          refine ⟨⟨hat.proph.seen b hb, fun hN => Finset.disjoint_left.1 hNV hN ?_⟩,
            by simp [MvLbl.names]⟩
          exact Finset.mem_union_left _
            (Finset.mem_union_right _ (List.mem_toFinset.2 (List.mem_map_of_mem hb))),
        hat.proph.nodup, hat.proph.apart, hat.proph.made⟩
      every := hat.every
      rest := by
        have h := hat.rest
        simp only at h ⊢
        rw [hθ'ρ]
        exact ⟨h.pool, h.tok, h.out, h.rest⟩
      tbl := by
        have h := hat.tbl
        simp only at h ⊢
        rw [hθ'ρ, hθ'σ]
        exact ⟨h.lk, h.th⟩
      restTbl := hat.restTbl
      dirty := by rw [hfx]; exact hat.dirty
      preFst := hat.preFst
      thPriv := hat.thPriv
      cpShare := cpShare_env hat.cpShare
      loose := by
        intro i hi n Q hQ
        rw [hpart_snd i] at hQ; exact hat.loose i hi n Q hQ
      prodR := hprod
      phase := Or.inr ⟨hne, hσo, hI'⟩
      libFree := ⟨s₁ ∪ N' ∪ (MvLbl.quiet : MvLbl 𝔸 W Fml Y).given, hp1,
        by
          erw [he1]
          exact hs₁e.mono
            (Finset.coe_subset.2 (Finset.subset_union_left.trans Finset.subset_union_left)), hX⟩
      tkFree := by
        show Disjoint (tkn p') x'.env.free
        rw [hfx, tkn_congr hp'2]; exact hat.tkFree
      gFree := by rw [hfx]; exact hat.gFree
      keyFree := by rw [hfx]; exact hat.keyFree
      slotPriv := by
        intro i hi
        rw [tkn_congr (hpart_snd i)]; exact hat.slotPriv i hi
      privLk := hat.privLk
      privTh := hat.privTh
      cpHeld := hat.cpHeld
      slotFree := by
        intro i hi
        rw [hfx, tkn_congr (hpart_snd i)]; exact hat.slotFree i hi
      privTk := by
        show Disjoint (tkn ((Env.liberal M sem E F).part (θ' • o'))) x.priv
        rw [tkn_congr htok']; exact hat.privTk
      freeSeen := by
        rw [hfx]; exact hat.freeSeen.trans (Finset.subset_union_left.trans Finset.subset_union_left)
      freeWait := by rw [hfx]; exact hat.freeWait
      pcFreeL := fun _ => by rw [hfx]; exact hat.pcFreeL hne
      knownL := Known.move hat.knownL hmove
      knownR := hK'
      fitL := ⟨zl', hzl'⟩
      fitR := ⟨za, hza⟩ }

end

end SSA.V7f394f5c.SC.Pool
