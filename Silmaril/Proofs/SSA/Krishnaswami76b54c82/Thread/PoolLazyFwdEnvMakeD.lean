module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvMakeC.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvQuiet.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdEnvMakeD
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.Named.liberal Env.liberal LbThr LibSt LibSt.supports_iff markHeld stripTok)
open _root_.SSA.V086d6bf5.SC.Pool (fwdk_keys_of)
open _root_.SSA.V15c66f83.SC.Pool (RoundPool.out_empty supports_noFree tkn_congr)
open _root_.SSA.V292a0645.SC.Pool (supports_lzOf)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt LzSt.seen_subset bdPerm bdPerm_apply_of lib_part_supports tkn)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn LzSt.noFree)
open _root_.SSA.Ve2a996fe.SC.Pool (BackInv Env.lazyOf Env.rest)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_fmk_quiet_of_make {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
    {o o' : LibSt 𝔸 S W Fml Y E.Q} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Y}
    (h : LbThr M sem E o B N l o') (hfr : o'.free ≠ o.free) : l = .quiet := by
  cases h with
  | own _ _ _ _ => rfl
  | @out σ₂ σ₂' g₁ g₁' q t B₀ N V P l hbs hmade hnew hprod =>
    simp only at hfr
    have hB₀ : B₀ ≠ ∅ := fun h => hfr (by rw [h, Finset.sdiff_empty])
    cases hbs with
    | base => rfl
    | fork => delta MvLbl.made at hmade; simp [Lbl.made] at hmade
    | stop => exact absurd rfl hB₀
    | stopRest => exact absurd rfl hB₀
    | ret => exact absurd rfl hB₀
    | node _ hn _ =>
      cases hn with
      | newlock => delta MvLbl.made at hmade; simp [Lbl.made] at hmade
      | join => exact absurd rfl hB₀
      | detach => exact absurd rfl hB₀
      | acquire => exact absurd rfl hB₀
      | release => exact absurd rfl hB₀
      | destroy => exact absurd rfl hB₀

theorem proof_fmk_thr_slot {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)]
    {X : Type u} [Nominal 𝔸 X] {σ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} (h : σ.pool.val s = some (c, p)) :
    Slot.thr s ∈ σ.slots ∧ σ.part g (.thr s) = p :=
  ⟨Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some h), Cfg.part_thr_of h⟩

theorem proof_fmk_lk_slot {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)]
    {X : Type u} [Nominal 𝔸 X] {σ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {ℓ : 𝔸}
    {R : Fml} {e : LockE (Part 𝔸 W Fml)} (h : σ.lk.val ℓ = some (R, e)) :
    Slot.lock ℓ ∈ σ.slots ∧ σ.part g (.lock ℓ) = e.part :=
  ⟨Cfg.lock_mem_slots.2 (FMap.mem_dom_of_eq_some h), by simp [Cfg.part, h]⟩

theorem proof_fmk_th_slot {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)]
    {X : Type u} [Nominal 𝔸 X] {σ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {a : 𝔸}
    {Q : Fml} {e : ThrE (Part 𝔸 W Fml)} (h : σ.th.val a = some (Q, e)) :
    Slot.ent a ∈ σ.slots ∧ σ.part g (.ent a) = e.part :=
  ⟨Cfg.ent_mem_slots.2 (FMap.mem_dom_of_eq_some h), by simp [Cfg.part, h]⟩

theorem proof_fmk_after (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    {start : Prop}
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop)
    (H : FwdHyp M sem E own G Rs F τz d Jr) (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸))
    (gh : BkGh 𝔸) (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (D : Finset 𝔸) (σr σr' : Cfg 𝔸 S W Fml Zr) (q q' : (Env.goOn M sem E F d).Q)
    (B N : Finset 𝔸) (lb : MvLbl 𝔸 W Fml Zr) (z : Part 𝔸 W Fml)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) (acc : Bool)
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x (D, σr, q) l)
    (hfit : FitsAt sem σr q.2.1 z) (hl : LRel NoRes lb (.quiet : MvLbl 𝔸 W Fml Y))
    (hm : BsEnv sem (Env.liberal M sem E F) q B N .quiet acc q')
    (hlb : LbThr M sem E q.2.2 B N .quiet q'.2.2)
    (hacc : acc = true → F q.2.2.env)
    (hMv : Move sem σr q.2.1 lb σr' q'.2.1) (hF : Fits sem σr' q'.2.1)
    (hB : Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1)) (hne : q.1.pool ≠ FMap.empty) :
    FwdMoveToW M sem E own G Rs F τz d θ pre start D acc (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') l := by
  have hW := H.back.w1
  have hsem := H.back.semEq
  have hNE := H.back.named
  have libN : (Env.liberal M sem E F).Named G :=
    Env.Named.liberal hW H.back.pers H.back.equiv H.back.noInv hsem hNE H.fEq
  cases hl

  have hsys : (sys M sem (Env.goOn M sem E F d)).move (D, σr, q) acc
      (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') :=
    EMove.mk hfit (Or.inr ⟨.quiet, LRel.quiet, hm⟩) hMv hF hB
  have hK' := Known.move hat.knownR hsys
  obtain ⟨ρ, g, o⟩ := q
  obtain ⟨ρ', g', o'⟩ := q'
  simp only at hlb hacc hMv hF hne hfit hK'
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
    rw [hro, FMap.val_empty] at hout
    exact absurd hout (by simp)
  | env hlibmv _ hok hprod =>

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
  have hθ'ρ : θ' • ρ = θ • ρ := hsρ.smul_eq_of_eqOn hθ's
  have hxo : θ' • o = x.env := (hso.smul_eq_of_eqOn hθ's).trans hat.env.symm
  set B' : Finset 𝔸 := B.map θ'.toEmbedding with hB'
  have hpart : ∀ q : (Env.liberal M sem E F).Q,
      (Env.liberal M sem E F).part (θ' • q) = θ' • (Env.liberal M sem E F).part q :=
    libN.part θ' hθ'G

  obtain ⟨s0, hGs0, hs0, hs0seen, hs0w⟩ := hI.libFix
  have hs0f : Supports (↑(s0 ∪ x.env.free) : Set 𝔸) x.env := by
    obtain ⟨h1, h2, h3, -, h5⟩ := LibSt.supports_iff.1 hs0
    have hs : (↑s0 : Set 𝔸) ⊆ ↑(s0 ∪ x.env.free) := Finset.coe_subset.2 Finset.subset_union_left
    exact LibSt.supports_iff.2 ⟨h1.mono hs, h2.mono hs, h3.mono hs, Finset.subset_union_right,
      h5.trans Finset.subset_union_left⟩
  have hseenP : Supports (↑x.seen : Set 𝔸) x.env.pool :=
    (LibSt.supports_iff.1 hs0).1.mono (Finset.coe_subset.2 hs0seen)

  have hlb' : LbThr M sem E x.env B' (N.map θ'.toEmbedding) .quiet (θ' • o') := by
    have h := hlb.smul H.back.equiv hsem hNE hθ'G
    rw [MvLbl.smul_quiet] at h
    rw [← hxo]; exact h
  obtain ⟨N₁, hN₁, hlb₁⟩ := fmk_lbThr_least hW H.back.pers H.back.noInv hlb' hseenP
  have hN₁s : N₁ ⊆ x.seen ∪ B' ∪ (MvLbl.quiet : MvLbl 𝔸 W Fml Z).names := by
    intro a ha
    have h1 := hN₁ ha
    simp only [Finset.mem_union, MvLbl.names, Finset.notMem_empty, or_false] at h1 ⊢
    rcases h1 with (h1 | h1) | h1
    · exact Or.inl h1
    · exact Or.inr h1
    · exact Or.inl (hat.freeSeen h1)
  have hB'N₁ : B' ⊆ N₁ := hlb₁.known hW
  obtain ⟨-, -, hfsub⟩ := fmk_lbThr_pool hW H.back.pers H.back.noInv hlb₁ hseenP
  have htok' : ((Env.liberal M sem E F).part (θ' • o')).2 = ((Env.liberal M sem E F).part x.env).2 := by
    rw [← hxo, hpart, hpart, Prod.smul_snd, Prod.smul_snd]
    exact congrArg (θ' • ·) hok
  have hok' : MvOk sem ((Env.liberal M sem E F).part x.env) (.quiet : MvLbl 𝔸 W Fml Y)
      ((Env.liberal M sem E F).part (θ' • o')) := htok'
  have hacc' : acc = true → F x.env.env := fun h => by rw [← hxo]; exact H.fEq θ' hθ'G _ (hacc h)

  have hGs0f : G ⊆ s0 ∪ x.env.free := hGs0.trans Finset.subset_union_left
  obtain ⟨hs0', -⟩ := hlb₁.made hW H.back.pers H.back.noInv hNE hGs0f hs0f
  set s' : Finset 𝔸 := s0 ∪ x.env.free ∪ B' ∪ (MvLbl.quiet : MvLbl 𝔸 W Fml Y).given with hs'
  have hs'L : Supports (↑s' : Set 𝔸) ((Env.liberal M sem E F).part (θ' • o')) :=
    lib_part_supports hs0'
  have hs'fix : ∀ a ∈ s', bdPerm pre a = a := by
    intro a ha
    rw [hs'] at ha; delta MvLbl.given at ha; simp only [Finset.union_empty, Finset.mem_union] at ha
    rcases ha with (ha | ha) | ha
    · exact hat.proph.fix (hs0seen ha) (Finset.disjoint_left.1 hs0w ha)
    · exact hat.proph.fix (hat.freeSeen ha) (Finset.disjoint_left.1 hat.freeWait ha)
    · have haV : a ∉ V := Finset.disjoint_left.1 hBV ha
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
      x.seen ∪ B' ∪ (MvLbl.quiet : MvLbl 𝔸 W Fml Z).names, x.park⟩ with hx'
  have hsh2 : (shown x').2 = (shown x).2 := by
    show (markHeld _ (stripTok x.priv p')).2 = (markHeld _ (stripTok x.priv x.prod)).2
    simp only [markHeld, stripTok, hp'2]
    rfl
  have hd : Disjoint B' (Dl ∪ supp (𝔸 := 𝔸) zl.1) :=
    hBV.mono_right (Finset.subset_union_left.trans (Finset.subset_union_left.trans
      Finset.subset_union_left))

  have hmove : (sys M sem (Env.lazyOf M sem E G Rs F)).move (Dl, σ, Sum.inl x) acc
      (Dl ∪ N₁ ∪ supp (𝔸 := 𝔸) zl.1, σ, Sum.inl x') := by
    refine EMove.mk (l := (.quiet : MvLbl 𝔸 W Fml Z)) hzl ?_ (Move.quiet hsh2) ⟨zl', hzl'⟩ hd
    show (Env.rest M sem (Env.liberal M sem E F) G (fun q : LibSt 𝔸 S W Fml Y E.Q => q.free) Rs
      fun x => F x.env).move x B' N₁ .quiet acc x'
    refine ⟨Or.inr (Or.inr ⟨.quiet, LRel.quiet, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩),
      Finset.disjoint_empty_left _, Finset.disjoint_empty_left _, hN₁s, fun a p h => by cases h⟩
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

  have hDσ : Supports (↑Dl : Set 𝔸) σ := hat.knownL.pool
  have hDx : Supports (↑Dl : Set 𝔸) x :=
    supports_lzOf (Q := LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) hat.knownL.state
  have hσlo : σ.out = FMap.empty := (RoundPool.out_empty hat.round) hσo
  have hkf0 := fwdk_keys_of hat.keyFree
  have hkf : Disjoint (σ.pool.dom ∪ σ.tok.dom ∪ σ.lk.dom ∪ σ.th.dom) x.env.free := by
    refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2
      ⟨?_, fmk_tok_free hat.slotFree⟩, ?_⟩, ?_⟩
    · exact hkf0.mono_left (Finset.subset_union_left.trans (Finset.subset_union_left.trans
        Finset.subset_union_left))
    · exact hkf0.mono_left (Finset.subset_union_right.trans Finset.subset_union_left)
    · exact hkf0.mono_left Finset.subset_union_right
  have hI' : BackInv (Q := E.Q) sem own G gh (Dl ∪ N₁ ∪ supp (𝔸 := 𝔸) zl.1) σ (LzSt.noFree x')
      ((Env.liberal M sem E F).part x'.env) (E.part x'.env.env) :=
    backInv_env_make (F := F) (y := x) (x₁ := x') H.back (l := (.quiet : MvLbl 𝔸 W Fml Z))
      LRel.quiet hlb₁ hok' hprodL ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hat.tkFree (hat.pcFreeL hne)
      hat.freeSeen hat.freeWait hkf
      (fun s c p hs => by
        obtain ⟨h1, h2⟩ := proof_fmk_thr_slot (g := (shown x)) hs
        rw [← h2]; exact hat.slotFree _ h1)
      (fun ℓ R e he => by
        obtain ⟨h1, h2⟩ := proof_fmk_lk_slot (g := (shown x)) he
        rw [← h2]; exact hat.slotFree _ h1)
      (fun a Q e he => by
        obtain ⟨h1, h2⟩ := proof_fmk_th_slot (g := (shown x)) he
        rw [← h2]; exact hat.slotFree _ h1)
      hI hDσ hDx hzl (Finset.disjoint_empty_left _)
      (Finset.disjoint_empty_left _) (Move.quiet hsh2) hd hσlo hσlo rfl rfl

  obtain ⟨s₁, hs₁p, hs₁e, hs₁f⟩ := hat.libFree
  obtain ⟨hp1, he1, -⟩ := fmk_lbThr_pool hW H.back.pers H.back.noInv hlb₁ hs₁p
  have hX : Disjoint (s₁ ∪ B' ∪ (x.env.free \ (θ' • o').free) ∪
      (MvLbl.quiet : MvLbl 𝔸 W Fml Y).given) (θ' • o').free := by
    refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2
      ⟨hs₁f.mono_right hfsub, ?_⟩, Finset.sdiff_disjoint⟩, Finset.disjoint_empty_left _⟩
    exact (hBV.mono_right (show x.env.free ⊆ V from
      Finset.subset_union_right.trans (Finset.subset_union_left.trans
        Finset.subset_union_left))).mono_right hfsub

  have hpart_snd : ∀ i, (σ.part (shown x') i).2 = (σ.part (shown x) i).2 := by
    intro i
    cases i with
    | env => exact hsh2
    | _ => rfl
  have hfx : x'.env.free ⊆ x.env.free := hfsub
  refine ⟨θ', pre, gh, x', _, _, hmove, Relation.ReflTransGen.refl,
    fun a ha hθa => hθ'A a (Finset.mem_filter.2 ⟨ha, hθa⟩), ?_, PreLink.refl⟩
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
          show b.2 ∉ x.seen ∪ B' ∪ (MvLbl.quiet : MvLbl 𝔸 W Fml Z).names
          simp only [Finset.mem_union, not_or]
          refine ⟨⟨hat.proph.seen b hb, fun hN => Finset.disjoint_left.1 hBV hN ?_⟩,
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
      preFst := hat.preFst
      thPriv := hat.thPriv
      cpShare := cpShare_env hat.cpShare
      loose := by
        intro i hi n Q hQ
        rw [hpart_snd i] at hQ; exact hat.loose i hi n Q hQ
      prodR := hprod
      phase := Or.inr ⟨hne, hσo, hI'⟩
      libFree := ⟨s₁ ∪ B' ∪ (x.env.free \ (θ' • o').free) ∪
          (MvLbl.quiet : MvLbl 𝔸 W Fml Y).given, hp1,
        by
          show Supports _ (θ' • o').env
          erw [he1]
          exact hs₁e.mono (Finset.coe_subset.2 (Finset.subset_union_left.trans
            (Finset.subset_union_left.trans Finset.subset_union_left))), hX⟩
      tkFree := by
        show Disjoint (tkn p') x'.env.free
        rw [tkn_congr hp'2]; exact hat.tkFree.mono_right hfx
      gFree := hat.gFree.mono_right hfx
      keyFree := hat.keyFree.mono_right hfx
      slotPriv := by
        intro i hi
        rw [tkn_congr (hpart_snd i)]; exact hat.slotPriv i hi
      privLk := hat.privLk
      privTh := hat.privTh
      cpHeld := hat.cpHeld
      slotFree := by
        intro i hi
        rw [tkn_congr (hpart_snd i)]; exact (hat.slotFree i hi).mono_right hfx
      privTk := by
        show Disjoint (tkn ((Env.liberal M sem E F).part (θ' • o'))) x.priv
        rw [tkn_congr htok']; exact hat.privTk
      freeSeen := hfx.trans (hat.freeSeen.trans (Finset.subset_union_left.trans
        Finset.subset_union_left))
      freeWait := hat.freeWait.mono_left hfx
      pcFreeL := fun _ => (hat.pcFreeL hne).mono_right hfx
      knownL := Known.move hat.knownL hmove
      knownR := hK'
      fitL := ⟨zl', hzl'⟩
      fitR := ⟨za, hza⟩ }

end

end SSA.V76b54c82.SC.Pool
