module

public import Silmaril.SSA.Krishnaswami.EEC.Sem.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwd.Defs

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwd
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (BackPool LzSt LzSt.start bdPerm)
open _root_.SSA.V35c1ddb8.SC.Pool (Proph)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.V76b54c82.SC.Pool (PreLink)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn LzSt.noFree)
open _root_.SSA.Ve2a996fe.SC.Pool (BackInv Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem CpReason.proof_free {lk : FMap 𝔸 (Fml × LockE (Part 𝔸 W Fml))} {P D : Finset 𝔸} {ℓ : 𝔸}
    (h : CpReason lk P D ℓ) :
    ∃ (R : Fml) (p : Part 𝔸 W Fml), lk.val ℓ = some (R, .free p) ∧ ℓ ∉ P := by
  cases h with
  | name hl hP _ => exact ⟨_, _, hl, hP⟩
  | cell hl hP _ _ => exact ⟨_, _, hl, hP⟩

theorem CpReason.proof_mono {lk lk' : FMap 𝔸 (Fml × LockE (Part 𝔸 W Fml))} {P P' D D' : Finset 𝔸}
    {ℓ : 𝔸} (h : CpReason lk P D ℓ)
    (hfr : ∀ (a : 𝔸) (R : Fml) (p : Part 𝔸 W Fml), lk.val a = some (R, .free p) → a ∉ P →
      ∃ R' : Fml, lk'.val a = some (R', .free p) ∧ a ∉ P')
    (hD : D ⊆ D') : CpReason lk' P' D' ℓ := by
  induction h with
  | name hl hP hn =>
    obtain ⟨R', hl', hP'⟩ := hfr _ _ _ hl hP
    exact .name hl' hP' (fun hd => hn (hd.mono_right hD))
  | cell hl hP hm _ ih =>
    obtain ⟨R', hl', hP'⟩ := hfr _ _ _ hl hP
    exact .cell hl' hP' hm ih

theorem proof_cpDirty_frame {lk lk' : FMap 𝔸 (Fml × LockE (Part 𝔸 W Fml))} {P P' D D' : Finset 𝔸}
    (h : ∀ (ℓ : 𝔸) (R : Fml) (p : Part 𝔸 W Fml), lk.val ℓ = some (R, .free p) → ℓ ∉ P →
      CpReason lk P D ℓ)
    (hfr : ∀ (a : 𝔸) (R : Fml) (p : Part 𝔸 W Fml), lk.val a = some (R, .free p) → a ∉ P →
      ∃ R' : Fml, lk'.val a = some (R', .free p) ∧ a ∉ P')
    (hbk : ∀ (a : 𝔸) (R : Fml) (p : Part 𝔸 W Fml), lk'.val a = some (R, .free p) → a ∉ P' →
      ∃ R' : Fml, lk.val a = some (R', .free p) ∧ a ∉ P)
    (hD : D ⊆ D') :
    ∀ (ℓ : 𝔸) (R : Fml) (p : Part 𝔸 W Fml), lk'.val ℓ = some (R, .free p) → ℓ ∉ P' →
      CpReason lk' P' D' ℓ := fun ℓ R p hl hP => by
  obtain ⟨R', hl', hP'⟩ := hbk ℓ R p hl hP
  exact (h ℓ R' p hl' hP').proof_mono hfr hD

theorem LzStepTo.proof_mono {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {T : Tbl 𝔸 W Fml} {V V' sn sn' : Finset 𝔸}
    {a b : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (h : LzStepTo M sem E G Rs F T V sn a b) (hV : V' ⊆ V) (hsn : sn ⊆ sn') :
    LzStepTo M sem E G Rs F T V' sn' a b := by
  obtain ⟨⟨lz, hm, hs, hd⟩, hlk, hth⟩ := h
  exact ⟨⟨lz, hm, hs.trans hsn, Finset.disjoint_of_subset_right hV hd⟩, hlk, hth⟩

theorem FMap.proof_smul_val_sub {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸]
    {β : Type u} [SMul (FinPerm 𝔸) β] (π : FinPerm 𝔸) {m m' : FMap 𝔸 β}
    (h : ∀ a b, m'.val a = some b → m.val a = some b) :
    ∀ a b, (π • m').val a = some b → (π • m).val a = some b := by
  intro a b hb
  rw [FMap.smul_val] at hb ⊢
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hb
  rw [h _ _ hc]
  rfl

theorem proof_tact_lk_held {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : TAct sem T p l T' p') {m : 𝔸} {R R' : Fml}
    (h1 : T.lk.val m = some (R, .held)) (h2 : T'.lk.val m = some (R', .held)) :
    T'.lk.val m = T.lk.val m := by
  cases h with
  | fork => rfl
  | stop => rfl
  | join => rfl
  | detach => rfl
  | newlock ℓ R₀ pR _ hnone _ _ =>
    by_cases hm : m = ℓ
    · subst hm; rw [hnone] at h1; cases h1
    · exact FMap.val_insert_of_ne _ hm _
  | acquire ℓ cl r _ _ hT _ _ =>
    by_cases hm : m = ℓ
    · subst hm; rw [hT] at h1; cases h1
    · exact FMap.val_insert_of_ne _ hm _
  | release ℓ cl pR _ _ _ _ _ _ =>
    by_cases hm : m = ℓ
    · subst hm
      have e : (T.lkIns m (cl.fml, .free pR)).lk.val m = some (cl.fml, .free pR) :=
        FMap.val_insert_self _ _ _
      rw [h2] at e; cases e
    · exact FMap.val_insert_of_ne _ hm _
  | destroy ℓ R₀ r _ hT _ =>
    by_cases hm : m = ℓ
    · subst hm; rw [hT] at h1; cases h1
    · exact FMap.val_erase_of_ne _ hm

theorem proof_tact_th_run {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : TAct sem T p l T' p') {m : 𝔸} {Q Q' : Fml}
    (h1 : T.th.val m = some (Q, .running)) (h2 : T'.th.val m = some (Q', .running)) :
    T'.th.val m = T.th.val m := by
  cases h with
  | fork a Q₀ hn _ =>
    by_cases hm : m = a
    · subst hm; rw [hn] at h1; cases h1
    · exact FMap.val_insert_of_ne _ hm _
  | stop a Q₀ pq _ _ _ =>
    by_cases hm : m = a
    · subst hm
      have e : (T.thIns m (Q₀, .stopped pq)).th.val m = some (Q₀, .stopped pq) :=
        FMap.val_insert_self _ _ _
      rw [h2] at e; cases e
    · exact FMap.val_insert_of_ne _ hm _
  | join a Q₀ pq _ _ _ =>
    by_cases hm : m = a
    · subst hm
      have e : (T.thDel m).th.val m = none := FMap.val_erase_self _ _
      rw [h2] at e; cases e
    · exact FMap.val_erase_of_ne _ hm
  | detach a Q₀ e0 _ _ _ _ =>
    by_cases hm : m = a
    · subst hm
      have e : (T.thDel m).th.val m = none := FMap.val_erase_self _ _
      rw [h2] at e; cases e
    · exact FMap.val_erase_of_ne _ hm
  | newlock => rfl
  | acquire => rfl
  | release => rfl
  | destroy => rfl

theorem proof_move_held_run {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    {X : Type u} {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml}
    {l : MvLbl 𝔸 W Fml X} (h : Move sem σ g l σ' g') :
    (∀ m (R R' : Fml), σ.lk.val m = some (R, .held) → σ'.lk.val m = some (R', .held) →
      σ'.lk.val m = σ.lk.val m) ∧
    ∀ m (Q Q' : Fml), σ.th.val m = some (Q, .running) → σ'.th.val m = some (Q', .running) →
      σ'.th.val m = σ.th.val m := by
  cases h with
  | quiet => exact ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  | cont => exact ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  | node hact _ =>
    cases hact with
    | fork _ _ hT _ => exact ⟨fun _ _ _ h1 h2 => proof_tact_lk_held hT h1 h2,
        fun _ _ _ h1 h2 => proof_tact_th_run hT h1 h2⟩
    | stop _ _ _ _ _ hT => exact ⟨fun _ _ _ h1 h2 => proof_tact_lk_held hT h1 h2,
        fun _ _ _ h1 h2 => proof_tact_th_run hT h1 h2⟩
    | gone => exact ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
    | node _ hT => exact ⟨fun _ _ _ h1 h2 => proof_tact_lk_held hT h1 h2,
        fun _ _ _ h1 h2 => proof_tact_th_run hT h1 h2⟩

theorem proof_own_fix {Q : Type u} [MulAction (FinPerm 𝔸) Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
    {gh : BkGh 𝔸} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q)} {gL gE : Part 𝔸 W Fml} {pre : List (𝔸 × 𝔸)}
    (hI : BackInv (Q := Q) sem own G gh D σ (LzSt.noFree x) gL gE) (hP : Proph pre x) {m : 𝔸}
    (hm : m ∈ x.pool.lk.dom ∪ x.pool.th.dom) : bdPerm pre m = m := by
  have hw : m ∉ x.wait := Finset.disjoint_left.1 hI.ownWait hm
  have hσ : Supports (↑x.seen : Set 𝔸) x.pool.toTbl := Cfg.supports_tbl hI.seenPool
  refine hP.fix ?_ hw
  rcases Finset.mem_union.1 hm with h | h
  · obtain ⟨⟨R, e⟩, he⟩ := FMap.mem_dom_iff.1 h
    exact (Tbl.supports_lk hσ he).1
  · obtain ⟨⟨R, e⟩, he⟩ := FMap.mem_dom_iff.1 h
    exact (Tbl.supports_th hσ he).1

theorem proof_lands_frame {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y}
    {θ θ' : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh gh' : BkGh 𝔸}
    {x x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r r' : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {Dl Dl' : Finset 𝔸} {σl σl' : Cfg 𝔸 S W Fml Z} {g g' : Part 𝔸 W Fml}
    {lz : MvLbl 𝔸 W Fml Z}
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r (Dl, σl, Sum.inl x))
    (hat' : FwdAtW M sem E own G Rs F τz d θ' pre gh' x' r' (Dl', σl', Sum.inl x'))
    (hMv : Move sem σl g lz σl' g')
    (hlk : x'.pool.lk = x.pool.lk) (hth : x'.pool.th = x.pool.th) (hpv : x'.priv = x.priv)
    (hpk : x'.park = x.park) :
    (∀ m, σl'.lk.val m ≠ σl.lk.val m → σl'.lk.val m = (θ' • r'.2.1).toTbl.lk.val m) ∧
    ∀ m, σl'.th.val m ≠ σl.th.val m → σl'.th.val m = (θ' • r'.2.1).toTbl.th.val m := by
  obtain ⟨hHeld, hRun⟩ := proof_move_held_run hMv
  have hT := hat'.tbl

  have hemp : ∀ (y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) (gy : Part 𝔸 W Fml)
      (sn : Finset 𝔸), y = LzSt.start S Y gy y.env sn →
      y.pool.lk = FMap.empty ∧ y.pool.th = FMap.empty ∧ y.park = emp ∧ y.priv = ∅ := by
    intro y gy sn hy
    rw [hy]
    exact ⟨rfl, rfl, rfl, rfl⟩
  have hcase : (x'.pool.lk = FMap.empty ∧ x'.pool.th = FMap.empty ∧ x'.park = emp) ∨
      (BackInv (Q := E.Q) sem own G gh Dl σl (LzSt.noFree x) ((Env.liberal M sem E F).part x.env)
        (E.part x.env.env) ∧
       BackInv (Q := E.Q) sem own G gh' Dl' σl' (LzSt.noFree x') ((Env.liberal M sem E F).part x'.env)
        (E.part x'.env.env)) := by
    rcases hat'.phase with ⟨-, gy, sn, hy, -⟩ | ⟨-, -, I'⟩
    · obtain ⟨h1, h2, h3, -⟩ := hemp x' gy sn hy
      exact Or.inl ⟨h1, h2, h3⟩
    rcases hat.phase with ⟨-, gy, sn, hy, -⟩ | ⟨-, -, I⟩
    · obtain ⟨h1, h2, h3, -⟩ := hemp x gy sn hy
      exact Or.inl ⟨hlk.trans h1, hth.trans h2, hpk.trans h3⟩
    · exact Or.inr ⟨I, I'⟩
  rcases hcase with ⟨h1, h2, h3⟩ | ⟨I, I'⟩
  ·
    refine ⟨fun m _ => ?_, fun m _ => ?_⟩
    · have e := hT.lk m
      have e1 : (bdPerm pre • x'.pool).lk.val m = none := by
        show (bdPerm pre • x'.pool.lk).val m = none
        rw [h1]; rfl
      rw [e1] at e
      have e2 : m ∉ x'.park.2.2.1.dom := by rw [h3]; exact Finset.notMem_empty _
      simp only [Finset.notMem_empty, false_or, e2, ite_false] at e
      exact e.symm
    · have e := hT.th m
      have e1 : m ∉ (bdPerm pre • x'.pool).th.dom := by
        show m ∉ (bdPerm pre • x'.pool.th).dom
        rw [h2]; exact Finset.notMem_empty _
      have e2 : m ∉ x'.park.2.1.dom := by rw [h3]; exact Finset.notMem_empty _
      rw [ite_eq_right e1, ite_eq_right (by simpa using e2)] at e
      exact e.symm
  have hP := hat.proph
  have hP' := hat'.proph
  refine ⟨fun m hne => ?_, fun m hne => ?_⟩
  · have e := hT.lk m
    cases hv : (bdPerm pre • x'.pool).lk.val m with
    | none =>
      rw [hv] at e
      by_cases hpm : m ∈ x'.park.2.2.1.dom
      · exfalso
        obtain ⟨-, R', hR'⟩ := I'.deadLk m hpm
        obtain ⟨-, R, hR⟩ := I.deadLk m (by show m ∈ x.park.2.2.1.dom; rw [← hpk]; exact hpm)
        exact hne (hHeld m R R' hR hR')
      · simp only [Finset.notMem_empty, false_or, hpm, ite_false] at e
        exact e.symm
    | some e0 =>
      rw [hv] at e
      have hv' : (bdPerm pre • x'.pool.lk).val m = some e0 := hv
      rw [FMap.smul_val] at hv'
      obtain ⟨e1, he1, rfl⟩ := Option.map_eq_some_iff.1 hv'
      have hm' : (bdPerm pre)⁻¹ m = m :=
        (proof_own_fix I' hP' (Finset.mem_union_left _ (FMap.mem_dom_of_eq_some he1))).symm.trans
          (FinPerm.apply_inv_self _ _)
      rw [hm'] at he1
      by_cases hpm : m ∈ x'.priv
      · exfalso
        have a1 : σl'.lk.val m = none := FMap.not_mem_dom_iff.1 fun hd =>
          Finset.disjoint_left.1 I'.privApart hpm (Finset.mem_union_left _ hd)
        have a2 : σl.lk.val m = none := FMap.not_mem_dom_iff.1 fun hd =>
          Finset.disjoint_left.1 I.privApart (hpv ▸ hpm) (Finset.mem_union_left _ hd)
        exact hne (a1.trans a2.symm)
      · obtain ⟨R, le⟩ := e1
        cases le with
        | held =>
          have : (bdPerm pre • (R, (LockE.held : LockE (Part 𝔸 W Fml)))).2.isHeld = true := rfl
          simp only [hpm, false_or, this] at e
          exact e.symm
        | free p =>
          exfalso
          have a1 := I'.cpLk m R p he1 hpm
          have a2 := I.cpLk m R p (by show x.pool.lk.val m = _; rw [← hlk]; exact he1)
            (by show m ∉ x.priv; rw [← hpv]; exact hpm)
          exact hne (hHeld m R R a2 a1)
  · have e := hT.th m
    by_cases hd : m ∈ (bdPerm pre • x'.pool).th.dom
    · exfalso
      have hd' : m ∈ (bdPerm pre • x'.pool.th).dom := hd
      rw [FMap.smul_dom] at hd'
      obtain ⟨a, ha, hma⟩ := Finset.mem_map.1 hd'
      have hfa : bdPerm pre a = a := proof_own_fix I' hP' (Finset.mem_union_right _ ha)
      have hma' : m = a := by rw [← hma, FinPerm.toEmbedding_apply, hfa]
      subst hma'
      have hpa : m ∈ x'.priv := hat'.thPriv ha
      have a1 : σl'.th.val m = none := FMap.not_mem_dom_iff.1 fun h =>
        Finset.disjoint_left.1 I'.privApart hpa (Finset.mem_union_right _ h)
      have a2 : σl.th.val m = none := FMap.not_mem_dom_iff.1 fun h =>
        Finset.disjoint_left.1 I.privApart (hpv ▸ hpa) (Finset.mem_union_right _ h)
      exact hne (a1.trans a2.symm)
    · by_cases hpm : m ∈ x'.park.2.1.dom
      · exfalso
        obtain ⟨-, Q', hQ'⟩ := I'.deadTh m hpm
        obtain ⟨-, Q, hQ⟩ := I.deadTh m (by show m ∈ x.park.2.1.dom; rw [← hpk]; exact hpm)
        exact hne (hRun m Q Q' hQ hQ')
      · simp only [hd, ite_false, Finset.notMem_empty, false_or, hpm] at e
        exact e.symm

theorem LzStepTo.proof_mk' {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {T : Tbl 𝔸 W Fml} {V sn : Finset 𝔸}
    {a b : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q} {lz : MvLbl 𝔸 W Fml Z}
    (hM : Move sem a.2.1 ((Env.lazyOf M sem E G Rs F).part a.2.2) lz b.2.1
      ((Env.lazyOf M sem E G Rs F).part b.2.2))
    (hs : lz.names ⊆ sn) (hd : Disjoint lz.names V)
    (hl : (∀ m, b.2.1.lk.val m ≠ a.2.1.lk.val m → b.2.1.lk.val m = T.lk.val m) ∧
      ∀ m, b.2.1.th.val m ≠ a.2.1.th.val m → b.2.1.th.val m = T.th.val m) :
    LzStepTo M sem E G Rs F T V sn a b :=
  ⟨⟨lz, hM, hs, hd⟩, hl.1, hl.2⟩

theorem LzStepTo.proof_quiet {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {T : Tbl 𝔸 W Fml} {V sn : Finset 𝔸}
    {a b : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (h2 : b.2.1 = a.2.1)
    (hp : ((Env.lazyOf M sem E G Rs F).part b.2.2).2 = ((Env.lazyOf M sem E G Rs F).part a.2.2).2) :
    LzStepTo M sem E G Rs F T V sn a b := by
  obtain ⟨Da, σa, qa⟩ := a
  obtain ⟨Db, σb, qb⟩ := b
  simp only at h2 hp ⊢
  subst h2
  exact ⟨⟨.quiet, Move.quiet hp, Finset.empty_subset _, Finset.disjoint_empty_left _⟩,
    fun m h => absurd rfl h, fun m h => absurd rfl h⟩

theorem LzStepTo.proof_of_tbl {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {T : Tbl 𝔸 W Fml} {V sn : Finset 𝔸}
    {a b : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q} {lz : MvLbl 𝔸 W Fml Z}
    (hM : Move sem a.2.1 ((Env.lazyOf M sem E G Rs F).part a.2.2) lz b.2.1
      ((Env.lazyOf M sem E G Rs F).part b.2.2))
    (hs : lz.names ⊆ sn) (hd : Disjoint lz.names V) (hT : b.2.1.toTbl = a.2.1.toTbl) :
    LzStepTo M sem E G Rs F T V sn a b :=
  ⟨⟨lz, hM, hs, hd⟩, fun m h => absurd (by rw [hT]) h, fun m h => absurd (by rw [hT]) h⟩

theorem proof_start_own_lk {Q : Type u} (π : FinPerm 𝔸) (g : Part 𝔸 W Fml) (q : Q) (sn : Finset 𝔸)
    (m : 𝔸) : (π • (LzSt.start S Y g q sn).pool).lk.val m = none ∧
      (π • (LzSt.start S Y g q sn).pool).th.val m = none :=
  ⟨rfl, rfl⟩

theorem MvRec.proof_of_own {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {Zr : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}
    {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
    {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ θ' : FinPerm 𝔸} {pre pre' : List (𝔸 × 𝔸)}
    {x x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {start : Prop} {D Dl : Finset 𝔸}
    {q q' : (Env.goOn M sem E F d).Q} {B N : Finset 𝔸} {lb : MvLbl 𝔸 W Fml Zr} {acc : Bool}
    {ek : Prop}
    (hlink : PreLink θ pre pre' start (D ∩ lb.names) Dl) (hpv : x.priv ⊆ x'.priv)
    (hthr : ∀ a ∈ q'.1.pool.dom, a ∈ q.1.pool.dom ∨ θ' a ∈ x'.priv ∨
      ∃ (z : Zr) (p : Part 𝔸 W Fml) (o : Option Fml), lb = .cont a z p o)
    (hlk : ∀ m e, (bdPerm pre' • x'.pool).lk.val m = some e →
      (bdPerm pre • x.pool).lk.val m = some e)
    (hth : ∀ m e, (bdPerm pre' • x'.pool).th.val m = some e →
      (bdPerm pre • x.pool).th.val m = some e) :
    MvRec M sem E F d θ pre x θ' pre' x' start D Dl q q' B N lb acc ek :=
  ⟨hlink, hpv, hthr, fun _ => hlk, fun _ => hth⟩

theorem MvRec.proof_start {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
    {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ θ' : FinPerm 𝔸} {pre pre' : List (𝔸 × 𝔸)}
    {g g' : Part 𝔸 W Fml} {o o' : LibSt 𝔸 S W Fml Y E.Q} {sn sn' : Finset 𝔸} {start : Prop}
    {D Dl : Finset 𝔸}
    {q q' : (Env.goOn M sem E F d).Q} {B N : Finset 𝔸} {lb : MvLbl 𝔸 W Fml Zr} {acc : Bool}
    {ek : Prop}
    (hlink : PreLink θ pre pre' start (D ∩ lb.names) Dl)
    (hthr : ∀ a ∈ q'.1.pool.dom, a ∈ q.1.pool.dom) :
    MvRec M sem E F d θ pre (LzSt.start S Y g o sn) θ' pre' (LzSt.start S Y g' o' sn') start D Dl
      q q' B N lb acc ek :=
  MvRec.proof_of_own hlink (Finset.empty_subset _) (fun a ha => Or.inl (hthr a ha))
    (fun m e h => by rw [(proof_start_own_lk _ _ _ _ m).1] at h; cases h)
    (fun m e h => by rw [(proof_start_own_lk _ _ _ _ m).2] at h; cases h)

theorem MvRec.proof_ofThr {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {Zr : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}
    {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
    {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ θ' : FinPerm 𝔸} {pre pre' : List (𝔸 × 𝔸)}
    {x x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {start : Prop} {D Dl : Finset 𝔸}
    {q q' : (Env.goOn M sem E F d).Q} {B N : Finset 𝔸} {lb : MvLbl 𝔸 W Fml Zr} {acc : Bool}
    (hlink : PreLink θ pre pre' start (D ∩ lb.names) Dl) (hpv : x.priv ⊆ x'.priv)
    (hthr : ∀ a ∈ q'.1.pool.dom, a ∈ q.1.pool.dom ∨ θ' a ∈ x'.priv) :
    MvRec M sem E F d θ pre x θ' pre' x' start D Dl q q' B N lb acc False :=
  ⟨hlink, hpv, fun a ha => (hthr a ha).imp_right Or.inl, False.elim, False.elim⟩

theorem MvRec.proof_mono_ek {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {Zr : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}
    {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
    {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ θ' : FinPerm 𝔸} {pre pre' : List (𝔸 × 𝔸)}
    {x x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {start : Prop} {D Dl : Finset 𝔸}
    {q q' : (Env.goOn M sem E F d).Q} {B N : Finset 𝔸} {lb : MvLbl 𝔸 W Fml Zr} {acc : Bool}
    {ek ek' : Prop} (hek : ek' → ek)
    (h : MvRec M sem E F d θ pre x θ' pre' x' start D Dl q q' B N lb acc ek) :
    MvRec M sem E F d θ pre x θ' pre' x' start D Dl q q' B N lb acc ek' :=
  ⟨h.link, h.priv, h.thr, fun e => h.ownLk (hek e), fun e => h.ownTh (hek e)⟩

theorem FwdMoveTo.proof_mono_ek {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {start : Prop} {D : Finset 𝔸}
    {q : (Env.goOn M sem E F d).Q} {B N : Finset 𝔸} {lb : MvLbl 𝔸 W Fml Zr} {acc : Bool}
    {ek ek' : Prop} {r' : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q} (hek : ek' → ek)
    (h : FwdMoveTo M sem E own G Rs F τz d θ pre x start D q B N lb acc ek r' l) :
    FwdMoveTo M sem E own G Rs F τz d θ pre x start D q B N lb acc ek' r' l := by
  obtain ⟨θ', pre', gh', x', s, l', h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨θ', pre', gh', x', s, l', h1, h2, h3, h4, h5, h6.proof_mono_ek hek⟩

theorem FwdMoveToW.proof_mono_ek {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {start : Prop} {D : Finset 𝔸}
    {q : (Env.goOn M sem E F d).Q} {B N : Finset 𝔸} {lb : MvLbl 𝔸 W Fml Zr} {acc : Bool}
    {ek ek' : Prop} {r' : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q} (hek : ek' → ek)
    (h : FwdMoveToW M sem E own G Rs F τz d θ pre x start D q B N lb acc ek r' l) :
    FwdMoveToW M sem E own G Rs F τz d θ pre x start D q B N lb acc ek' r' l := by
  obtain ⟨θ', pre', gh', x', s, l', h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨θ', pre', gh', x', s, l', h1, h2, h3, h4, h5, h6.proof_mono_ek hek⟩

theorem proof_thr_of_back {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y}
    {θ θ' : FinPerm 𝔸} {pre pre' : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {D : Finset 𝔸}
    {σr : Cfg 𝔸 S W Fml Zr} {q : (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    {σl' : Cfg 𝔸 S W Fml Z} {ρ' : Cfg 𝔸 S W Fml Y}
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x (D, σr, q) l)
    (hrest : BackPool (bdPerm pre') σl' x' (θ' • ρ'))
    (hag : ∀ a ∈ D, θ' a = θ a)
    (hsub : (bdPerm pre' • x'.pool).pool.dom ⊆ (bdPerm pre • x.pool).pool.dom) :
    ∀ a ∈ ρ'.pool.dom, a ∈ q.1.pool.dom := by
  intro a ha
  have h1 : θ' a ∈ (θ' • ρ').pool.dom := by
    show θ' a ∈ (θ' • ρ'.pool).dom
    rw [FMap.smul_dom]
    exact Finset.mem_map_of_mem _ ha
  rw [hrest.pool] at h1
  have h2 := hsub h1
  rw [← hat.rest.pool] at h2
  have h3 : θ' a ∈ (θ • q.1.pool).dom := h2
  rw [FMap.smul_dom] at h3
  obtain ⟨b, hb, hba⟩ := Finset.mem_map.1 h3
  have hbD : b ∈ D := by
    have hs : Supports (↑D : Set 𝔸) q := hat.knownR.state
    have hsp : Supports (↑D : Set 𝔸) q.1.pool := fun π hπ => by
      have := congrArg (fun y : (Env.goOn M sem E F d).Q => y.1.pool) (hs π hπ)
      exact this
    exact FMap.dom_subset_of_supports hsp hb
  have e : θ' b = θ' a := by rw [hag b hbD]; exact hba
  rw [← θ'.injective e]
  exact hb

theorem proof_fwdMoveOk_of {M : Machine 𝔸 S W} {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
 {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {Jr : Zr → Part 𝔸 W Fml → Prop}
    (hE : FwdMoveEnvOk M sem E own G Rs F τz d Jr)
    (hT : FwdMoveThrOk M sem E own G Rs F τz d Jr)
    (hC : FwdMoveContOk M sem E own G Rs F τz d Jr) :
    FwdMoveOk M sem E own G Rs F τz d Jr := by
  intro H θ pre gh x D σr σr' q q' B N lb z l acc hat hfit hmv hMv hF hB hck htk hst hJ ho hp ho'

  have henvA : ∀ l₀ : MvLbl 𝔸 W Fml Y, LRel NoRes lb l₀ →
      BsEnv sem (Env.liberal M sem E F) q B N l₀ acc q' →
      FwdMoveTo M sem E own G Rs F τz d θ pre x (q.1.pool = FMap.empty) D q B N lb acc True
        (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') l := fun l₀ hl henv =>
    hE H θ pre gh x D σr σr' q q' B N lb l₀ z l acc hat hfit hl henv hMv hF hB
      (hck l₀ hl henv).1 (hck l₀ hl henv).2 hJ ho hp ho'
  rcases hmv with ⟨hrs, hacc⟩ | ⟨l₀, hl, henv⟩
  · cases hrs with
    | thr hl hb =>
      by_cases hek : (∃ l₀ : MvLbl 𝔸 W Fml Y, LRel NoRes lb l₀ ∧
          BsEnv sem (Env.liberal M sem E F) q B N l₀ acc q') ∨
        ∃ (s : 𝔸) (z : Zr) (p : Part 𝔸 W Fml) (o : Option Fml), lb = .cont s z p o
      · rcases hek with ⟨l₀, hl₀, henv⟩ | ⟨s, zz, p, o, rfl⟩
        · exact (henvA l₀ hl₀ henv).proof_mono_ek fun _ => trivial
        · exact (LRel.not_cont hl).elim
      · exact (hT H θ pre gh x D σr σr' q q' B N lb _ z l acc hat hfit hl hb hacc hMv hF hB
          (fun lz => htk lz (RsThr.thr hl hb)) (fun a p => hst a p (RsThr.thr hl hb)) hJ ho hp
          ho').proof_mono_ek hek
    | resume h1 h2 h3 =>
      exact (hC H θ pre gh x D σr σr' _ _ ∅ ∅ _ _ _ _ z l acc hat hfit (RsThr.resume h1 h2 h3)
        hacc hMv hF hB (fun lz => htk lz (RsThr.resume h1 h2 h3)) hJ ho hp ho').proof_mono_ek
        fun _ => trivial
  · exact (henvA l₀ hl henv).proof_mono_ek fun _ => trivial

end

theorem PreLink.proof_mono_dr {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸]
    {θ : FinPerm 𝔸} {pre pre' : List (𝔸 × 𝔸)} {start : Prop}
    {Dr Dr' Dl : Finset 𝔸} (hr : Dr ⊆ Dr') (h : PreLink θ pre pre' start Dr Dl) :
    PreLink θ pre pre' start Dr' Dl :=
  fun b hb => (h b hb).imp id fun ⟨h1, h2, h3⟩ => ⟨h1, h2, hr h3⟩

end SSA.V7f394f5c.SC.Pool
