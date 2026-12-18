module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageLink.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolStageFirst
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt LibSt.supports_iff)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt LzSt.start LzSt.supports_iff tkn)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.V6807f849.SC.Pool (tkn_subset_supp)
open _root_.SSA.V79f482db.SC.Pool (StageOk)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn LibSt.noFree RoundPool)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] in
private theorem lf_part_one {X X' : Type u} {T : Tbl 𝔸 W Fml} {t : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {c' : Tree (thrSigF 𝔸 Fml S).R X'} {p g g' : Part 𝔸 W Fml}
    {o : Option Fml} (i : Slot 𝔸) (hi : i ≠ .env) :
    (Cfg.one T t c p o : Cfg 𝔸 S W Fml X).part g i =
      (Cfg.one T t c' p o : Cfg 𝔸 S W Fml X').part g' i := by
  cases i with
  | thr a =>
    by_cases ha : a = t
    · subst ha
      simp [Cfg.part, Cfg.one]
    · simp [Cfg.part, Cfg.one, FMap.val_single_of_ne ha]
  | env => exact absurd rfl hi
  | _ => rfl

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] in
private theorem lf_fitsAt_one {X X' : Type u} {T : Tbl 𝔸 W Fml} {t : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {c' : Tree (thrSigF 𝔸 Fml S).R X'} {p g z : Part 𝔸 W Fml}
    {o : Option Fml} (h : FitsAt sem (Cfg.one T t c p o) g z) :
    FitsAt sem (Cfg.one T t c' p o) g z := by
  have hs : (Cfg.one T t c' p o : Cfg 𝔸 S W Fml X').slots = (Cfg.one T t c p o).slots := rfl
  have hp : (Cfg.one T t c' p o : Cfg 𝔸 S W Fml X').part g = (Cfg.one T t c p o).part g := by
    funext i
    by_cases hi : i = .env
    · subst hi; rfl
    · exact lf_part_one i hi
  exact ⟨by rw [hs, hp]; exact h.prod, h.agree, h.good, h.out⟩

private theorem lf_supports_one {X X' : Type u} [Nominal 𝔸 X] [Nominal 𝔸 X'] {E : SSA.Pool.Env 𝔸 W Fml X}
    [MulAction (FinPerm 𝔸) E.Q] {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t : 𝔸} {p : Part 𝔸 W Fml}
    {o : Option Fml} {q : E.Q} (h : Start E D T t p o q) {c : Tree (thrSigF 𝔸 Fml S).R X'}
    (hc : Supports (↑D : Set 𝔸) c) : Supports (↑D : Set 𝔸) (Cfg.one T t c p o) :=
  Cfg.supports_iff.2 ⟨h.tbl,
    FMap.supports_single (Finset.mem_coe.2 h.id) (supports_pair hc (supports_iff_supp.2 h.part)),
    FMap.supports_empty, fun π _ => NomSepAlg.smul_emp π,
    supports_tokOne (Finset.mem_coe.2 h.id) fun Q hQ => supports_iff_supp.2 (h.tok Q hQ)⟩

private theorem lf_supports_nil {X : Type u} [Nominal 𝔸 X] (s : Set 𝔸) :
    Supports s (⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml X) :=
  Cfg.supports_iff.2 ⟨Tbl.supports_iff.2 ⟨FMap.supports_empty, FMap.supports_empty⟩,
    FMap.supports_empty, FMap.supports_empty, fun π _ => NomSepAlg.smul_emp π,
    FMap.supports_empty⟩

private theorem lf_lk_part {X : Type u} [Nominal 𝔸 X] {s : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X}
    (h : Supports (↑s : Set 𝔸) σ) {ℓ : 𝔸} {e : Fml × LockE (Part 𝔸 W Fml)}
    (he : σ.lk.val ℓ = some e) : supp (𝔸 := 𝔸) e.2.part ⊆ s := by
  obtain ⟨R, le⟩ := e
  have h1 := (Tbl.supports_lk (Cfg.supports_tbl h) he).2.2
  cases le with
  | free r => exact LockE.supp_of_free h1
  | held => show supp (𝔸 := 𝔸) (emp : Part 𝔸 W Fml) ⊆ s; rw [supp_emp]; exact Finset.empty_subset _

private theorem lf_th_part {X : Type u} [Nominal 𝔸 X] {s : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X}
    (h : Supports (↑s : Set 𝔸) σ) {a : 𝔸} {e : Fml × ThrE (Part 𝔸 W Fml)}
    (he : σ.th.val a = some e) : supp (𝔸 := 𝔸) e.2.part ⊆ s := by
  obtain ⟨Q, te⟩ := e
  have h1 := (Tbl.supports_th (Cfg.supports_tbl h) he).2.2
  cases te with
  | stopped r => exact ThrE.supp_of_stopped h1
  | running => show supp (𝔸 := 𝔸) (emp : Part 𝔸 W Fml) ⊆ s; rw [supp_emp]; exact Finset.empty_subset _

private theorem lf_supp_part {X : Type u} [Nominal 𝔸 X] {s : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X}
    (h : Supports (↑s : Set 𝔸) σ) (g : Part 𝔸 W Fml) (i : Slot 𝔸) (hi : i ≠ .env) :
    supp (𝔸 := 𝔸) (σ.part g i) ⊆ s := by
  have he : supp (𝔸 := 𝔸) (emp : Part 𝔸 W Fml) ⊆ s := by
    rw [supp_emp]; exact Finset.empty_subset _
  cases i with
  | thr t =>
    cases e : σ.pool.val t with
    | none => rw [show σ.part g (.thr t) = emp by simp [Cfg.part, e]]; exact he
    | some c => rw [Cfg.part_thr_of e]; exact (Cfg.supports_thr h e).2.2
  | tok t => exact Cfg.supp_tokPart h
  | lock ℓ =>
    cases e : σ.lk.val ℓ with
    | none => rw [show σ.part g (.lock ℓ) = emp by simp [Cfg.part, e]]; exact he
    | some c => rw [Cfg.part_lock_of e]; exact lf_lk_part h e
  | ent a =>
    cases e : σ.th.val a with
    | none => rw [show σ.part g (.ent a) = emp by simp [Cfg.part, e]]; exact he
    | some c => rw [Cfg.part_ent_of e]; exact lf_th_part h e
  | out t =>
    cases e : σ.out.val t with
    | none => rw [show σ.part g (.out t) = emp by simp [Cfg.part, e]]; exact he
    | some c =>
      rw [show σ.part g (.out t) = c.2 by simp [Cfg.part, e]]
      exact (Cfg.supports_out h e).2.2
  | rest => exact Cfg.supp_rest h
  | env => exact absurd rfl hi

theorem LFirst.proof_fwd_start {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)}
    {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)} {sd : Finset 𝔸}
    {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')}
    {τ : A → A'} (H : UnifHypR M sem J J' sd c c' τ)
    {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop} {G : Finset 𝔸}
    {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t : 𝔸} {a : A} {p : Part 𝔸 W Fml} {ot : Option Fml}
    {o : LibSt 𝔸 S W Fml Y E.Q}
    (hLz : (Env.lazyOf M sem E G Rs F).Named D)
    (hGo : (Env.goOn M sem E F (Tree.go c)).Named D)
    (hsdG : sd ⊆ G) (hF : LFirst M sem E F G D T t p ot o) (hm : (a, p) ∈ J D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hconf : ∃ s₀ : Finset 𝔸,
      Supports (↑s₀ : Set 𝔸) (Cfg.one T t (Tree.ret (τ a) : Tree (thrSigF 𝔸 Fml S).R A') p ot) ∧
      Disjoint s₀ o.free)
    {R : FinPerm 𝔸 → List (𝔸 × 𝔸) → BkGh 𝔸 → LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q) →
      Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q →
      Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q → Prop}
    (hstart : ∀ (D : Finset 𝔸) (σr : Cfg 𝔸 S W Fml (Y ⊕ A)) (σ : Cfg 𝔸 S W Fml (Y ⊕ A'))
        (g : Part 𝔸 W Fml) (o : LibSt 𝔸 S W Fml Y E.Q) (sn : Finset 𝔸),
      RoundPool (Sum.map id τ) σr σ → σr.toTbl = σ.toTbl →
      PreStart M sem E G Rs F D σ g (LibSt.noFree o) sn →
      Known (Env.lazyOf M sem E G Rs F) D σ (Sum.inl (LzSt.start S Y g o sn)) →
      (∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) o.pool ∧ Supports (↑s : Set 𝔸) o.env ∧
        Disjoint s o.free) →
      Disjoint (tkn g) o.free → Disjoint G o.free →
      Disjoint (σ.pool.dom ∪ σ.out.dom ∪ σ.lk.dom ∪ σ.th.dom) o.free →
      (∀ i ∈ σ.slots, Disjoint (tkn (σ.part g i)) o.free) → o.free ⊆ sn → Fits sem σ g →
      g = (Env.liberal M sem E F).part o →
      Known (Env.goOn M sem E F (Tree.go c)) D σr
        ((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y), g, o) →
      StageOk M sem J sd G c c' τ D σr g o →
      R 1 [] ⟨∅⟩ (LzSt.start S Y g o sn)
        (D, σr, ((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y), g, o))
        (D, σ, Sum.inl (LzSt.start S Y g o sn))) :
    R 1 [] ⟨∅⟩ (LzSt.start S Y ((Env.liberal M sem E F).part o) o D)
      (D, Cfg.one T t (c a) p ot,
        ((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y),
          (Env.liberal M sem E F).part o, o))
      (D, Cfg.one T t (Tree.bind (c a) (Tree.rmap τ)) p ot,
        Sum.inl (LzSt.start S Y ((Env.liberal M sem E F).part o) o D)) := by
  set g := (Env.liberal M sem E F).part o with hg
  obtain ⟨s₀, hs₀, hs₀f⟩ := hconf
  have hsdD : sd ⊆ D := hsdG.trans hF.gD
  have hDo : Supports (↑D : Set 𝔸) o := hF.start.state
  have hDg : Supports (↑D : Set 𝔸) g :=
    supports_iff_supp.2 (hF.start.env.supp_part (Finset.Subset.refl _) hDo)
  have hDa : Supports (↑D : Set 𝔸) a := fun π hπ =>
    Tree.ret_inj ((Tree.smul_ret π a).symm.trans (ha π hπ))
  have hca : Supports (↑D : Set 𝔸) (c a) := H.hcs.apply_of hsdD hDa
  have hbca : Supports (↑D : Set 𝔸) (Tree.bind (c a) (Tree.rmap τ) :
      Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) :=
    ((H.hcs.bind (funSupports_rmap (Y := Y) H.hτs)).mono (by simp)).apply_of hsdD hDa

  have hlz : ∀ x : LibSt 𝔸 S W Fml Y E.Q, Supports (↑D : Set 𝔸) x →
      Known (Env.lazyOf M sem E G Rs F) D (Cfg.one T t (Tree.bind (c a) (Tree.rmap τ)) p ot)
        (Sum.inl (LzSt.start S Y g x D)) := by
    intro x hx
    have hst : Supports (↑D : Set 𝔸) (LzSt.start S Y g x D : LzSt 𝔸 S W Fml Y
        (LibSt 𝔸 S W Fml Y E.Q)) :=
      LzSt.supports_iff.2 ⟨lf_supports_nil _, hDg, hx, Finset.empty_subset _,
        Finset.empty_subset _, by simp [LzSt.start], subset_refl _,
        fun π _ => NomSepAlg.smul_emp π⟩
    exact ⟨hLz, lf_supports_one hF.start hbca, fun π hπ => congrArg Sum.inl (hst π hπ)⟩

  have hτa : Supports (↑s₀ : Set 𝔸) (Tree.ret (τ a) : Tree (thrSigF 𝔸 Fml S).R A') :=
    (Cfg.supports_thr hs₀ (FMap.val_single_self _ _)).2.1
  have hts₀ : t ∈ s₀ := (Cfg.supports_thr hs₀ (FMap.val_single_self _ _)).1
  have hT₀ := Tbl.supports_iff.1 (Cfg.supports_tbl hs₀)
  refine hstart D _ _ g o D ?round rfl ?pre (hlz o hDo) hF.lib.conf hF.tkFree hF.lib.gFree
    ?dom ?slots hF.freeD (let ⟨z, hz⟩ := hF.fit; ⟨z, lf_fitsAt_one hz⟩) rfl ?known ?stage
  case round =>
    have hr : (Tree.rmap τ : Y ⊕ A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) =
        fun z => Tree.ret (Sum.map id τ z) := by
      funext z; cases z <;> rfl
    refine ⟨fun t' => ?_, fun t' => ?_, rfl, rfl⟩
    · by_cases ht : t' = t
      · subst ht; simp [Cfg.one, hr]
      · simp [Cfg.one, FMap.val_single_of_ne ht]
    · simp [Cfg.one]
  case pre =>
    obtain ⟨hDop, hDopr, hDoe, -, hDopv⟩ := LibSt.supports_iff.1 hDo
    have hDo' : Supports (↑D : Set 𝔸) (LibSt.noFree o) :=
      LibSt.supports_iff.2 ⟨hDop, hDopr, hDoe, Finset.empty_subset _, hDopv⟩
    have hK := hlz (LibSt.noFree o) hDo'
    have hthr := hF.thr
    simp only [Finset.mem_union, not_or] at hthr
    obtain ⟨⟨hto, htoo⟩, htp⟩ := hthr
    have hpd : (Cfg.one T t (Tree.bind (c a) (Tree.rmap τ)) p ot :
        Cfg 𝔸 S W Fml (Y ⊕ A')).pool.dom = {t} := FMap.dom_single _ _
    have hod : (Cfg.one T t (Tree.bind (c a) (Tree.rmap τ)) p ot :
        Cfg 𝔸 S W Fml (Y ⊕ A')).out.dom = ∅ := rfl
    have htd : (Cfg.one T t (Tree.bind (c a) (Tree.rmap τ)) p ot :
        Cfg 𝔸 S W Fml (Y ⊕ A')).tok.dom ⊆ {t} := by
      show (tokOne t ot).dom ⊆ {t}
      cases ot <;> simp [tokOne]
    exact
      { known := hK
        seen := ⟨subset_rfl, hF.gD, hDo', hDg⟩
        libProd := hF.lib.prod
        conf := ⟨D, hK.pool, Finset.disjoint_empty_right _⟩
        libConf := ⟨D, hDop, hDoe, Finset.disjoint_empty_right _⟩
        outThr := by rw [hod]; exact Finset.disjoint_empty_left _
        libThr := by
          rw [hpd]; exact Finset.disjoint_singleton_right.2 hto
        libTok := by
          refine Finset.disjoint_of_subset_left htd (Finset.disjoint_singleton_left.2 ?_)
          simp only [Finset.mem_union, not_or]; exact ⟨hto, htoo⟩
        libPrivThr := by
          rw [hpd]; exact Finset.disjoint_singleton_right.2 htp
        libOld := hF.lib.old
        tkFree := Finset.disjoint_empty_right _
        gFree := Finset.disjoint_empty_right _
        oldTok := fun z hz => hF.oldTok z (lf_fitsAt_one hz)
        apart := by
          rw [hpd, hod, Finset.union_empty]
          exact Finset.disjoint_singleton_left.2 hF.thr }
  case dom =>
    have hpd : (Cfg.one T t (Tree.bind (c a) (Tree.rmap τ)) p ot :
        Cfg 𝔸 S W Fml (Y ⊕ A')).pool.dom = {t} := FMap.dom_single _ _
    have hod : (Cfg.one T t (Tree.bind (c a) (Tree.rmap τ)) p ot :
        Cfg 𝔸 S W Fml (Y ⊕ A')).out.dom = ∅ := rfl
    have hlk : (Cfg.one T t (Tree.bind (c a) (Tree.rmap τ)) p ot :
        Cfg 𝔸 S W Fml (Y ⊕ A')).lk.dom ⊆ s₀ := FMap.dom_subset_of_supports hT₀.1
    have hth : (Cfg.one T t (Tree.bind (c a) (Tree.rmap τ)) p ot :
        Cfg 𝔸 S W Fml (Y ⊕ A')).th.dom ⊆ s₀ := FMap.dom_subset_of_supports hT₀.2
    rw [hpd, hod, Finset.union_empty]
    refine hs₀f.mono_left (Finset.union_subset (Finset.union_subset ?_ hlk) hth)
    exact Finset.singleton_subset_iff.2 hts₀
  case slots =>
    intro i _
    by_cases hi : i = .env
    · subst hi; exact hF.tkFree
    · rw [lf_part_one (c' := (Tree.ret (τ a) : Tree (thrSigF 𝔸 Fml S).R A')) (g' := emp) i hi]
      exact hs₀f.mono_left ((tkn_subset_supp _).trans (lf_supp_part hs₀ emp i hi))
  case known =>
    exact ⟨hGo, lf_supports_one hF.start hca,
      supports_pair (lf_supports_nil _) (supports_pair hDg hDo)⟩
  case stage =>
    have hτa' : Supports (↑s₀ : Set 𝔸) (τ a) := fun π hπ =>
      Tree.ret_inj ((Tree.smul_ret π (τ a)).symm.trans (hτa π hπ))
    have hc' : Supports (↑(s₀ ∪ sd) : Set 𝔸) (c' (τ a)) :=
      H.hcs'.apply_of Finset.subset_union_right
        (hτa'.mono (Finset.coe_subset.2 Finset.subset_union_left))
    have hpp : supp (𝔸 := 𝔸) p ⊆ s₀ := (Cfg.supports_thr hs₀ (FMap.val_single_self _ _)).2.2
    obtain ⟨hT, -, -, -, htk⟩ := Cfg.supports_iff.1 hs₀
    have hsub : (↑s₀ : Set 𝔸) ⊆ ↑(s₀ ∪ sd) := Finset.coe_subset.2 Finset.subset_union_left
    refine ⟨hsdG, hF.gD, ⟨T, t, a, p, ot, rfl, hm, ha, hF.start.id, hF.stop, s₀ ∪ sd, ?_, ?_⟩,
      let ⟨z, hz⟩ := hF.fit; ⟨z, lf_fitsAt_one hz⟩⟩
    · refine Cfg.supports_iff.2 ⟨hT.mono hsub, FMap.supports_single (hsub hts₀)
        (supports_pair hc' (supports_iff_supp.2 (hpp.trans Finset.subset_union_left))),
        FMap.supports_empty, fun π _ => NomSepAlg.smul_emp π, htk.mono hsub⟩
    · exact Finset.disjoint_union_left.2 ⟨hs₀f, hF.lib.gFree.mono_left hsdG⟩

end

end SSA.V76b54c82.SC.Pool
