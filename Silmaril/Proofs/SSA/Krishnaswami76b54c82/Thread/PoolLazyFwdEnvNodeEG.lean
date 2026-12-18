module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvNodeEC.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdEnvNodeEG
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (markHeld stripTok)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt tkn)
open _root_.SSA.V6807f849.SC.Pool (stripTok_join stripTok_of_disjoint sub_of_slot)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml]

theorem proof_feg_mark_at {ca cc : LCell Fml} {y : Option (LCell Fml)}
    (h : OJoin (some ca) y (some cc)) (hcc : cc.held = false) :
    OJoin (some (ca.setHeld true)) y (some (cc.setHeld true)) := by
  cases y with
  | none =>
    obtain rfl : cc = ca := Option.some.inj (OJoin.none_right_iff.1 h)
    exact OJoin.none_right _
  | some cb =>
    obtain ⟨h1, h2, h3, -, h5⟩ := LCell.cjoin_iff.1 (OJoin.some_iff.1 h)
    have hb : cb.held = false := by
      rw [hcc] at h5
      cases hcb : cb.held
      · rfl
      · rw [hcb, Bool.or_true] at h5; cases h5
    refine OJoin.some_iff.2 (LCell.cjoin_iff.2 ⟨h1, h2, h3, ?_, ?_⟩)
    · rintro ⟨-, hb'⟩
      rw [hb] at hb'
      cases hb'
    · simp

theorem proof_feg_shown_join {P H : Finset 𝔸} {a b c : Part 𝔸 W Fml} (h : Join a b c)
    (hb : Disjoint (tkn b) P) (hHP : Disjoint H P)
    (ha : ∀ m ∈ H, (a.2.2.1.val m).isSome)
    (hc : ∀ m ∈ H, ∀ cl, c.2.2.1.val m = some cl → cl.held = false) :
    Join (markHeld H (stripTok P a)) b (markHeld H (stripTok P c)) := by
  have h1 := stripTok_join (P := P) h
  rw [stripTok_of_disjoint hb] at h1
  obtain ⟨j1, j2, j3, j4⟩ := part_join_iff.1 h1
  refine part_join_iff.2 ⟨j1, j2, fun m => ?_, j4⟩
  have hm3 : OJoin (if m ∈ P then none else a.2.2.1.val m) (b.2.2.1.val m)
      (if m ∈ P then none else c.2.2.1.val m) := j3 m
  show OJoin (if m ∈ H then ((if m ∈ P then none else a.2.2.1.val m)).map _
      else (if m ∈ P then none else a.2.2.1.val m)) (b.2.2.1.val m)
    (if m ∈ H then ((if m ∈ P then none else c.2.2.1.val m)).map _
      else (if m ∈ P then none else c.2.2.1.val m))
  by_cases hm : m ∈ H
  · have hmP : m ∉ P := Finset.disjoint_left.1 hHP hm
    rw [ite_eq_left hm, ite_eq_left hm, ite_eq_right hmP, ite_eq_right hmP]
    rw [ite_eq_right hmP, ite_eq_right hmP] at hm3
    obtain ⟨ca, hca⟩ := Option.isSome_iff_exists.1 (ha m hm)
    rw [hca] at hm3 ⊢
    cases hcm : c.2.2.1.val m with
    | none =>
      rw [hcm] at hm3
      exact absurd ((OJoin.eq_none_iff hm3).1 rfl).1 (by simp)
    | some cc =>
      rw [hcm] at hm3
      exact proof_feg_mark_at hm3 (hc m hm cc hcm)
  · rw [ite_eq_right hm, ite_eq_right hm]
    exact hm3

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml]

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]

theorem proof_feg_give {X : Type u} {σ : Cfg 𝔸 S W Fml X} {gL gL₁ k z : Part 𝔸 W Fml}
    {P H : Finset 𝔸} (hz : BigJoin (σ.part gL) σ.slots z) (hj : Join gL₁ k gL)
    (hk : Disjoint (tkn k) P) (hHP : Disjoint H P)
    (hsh : ∀ m ∈ H, ∃ i ∈ σ.slots, i ≠ Slot.env ∧ ((σ.part gL i).2.2.1.val m).isSome)
    (hfr : ∀ m ∈ H, ∀ cl, z.2.2.1.val m = some cl → cl.held = false) :
    ∃ z₁, BigJoin (σ.part gL₁) σ.slots z₁ ∧ Join z₁ k z ∧
      Join (markHeld H (stripTok P z₁)) k (markHeld H (stripTok P z)) := by
  obtain ⟨z₁, h1, h2⟩ := fen_env_frame hz hj
  refine ⟨z₁, h1, h2, proof_feg_shown_join h2 hk hHP (fun m hm => ?_) hfr⟩
  obtain ⟨i, hi, hne, hc⟩ := hsh m hm
  rw [shA_part_ne_env σ gL gL₁ hne] at hc
  obtain ⟨r, hr⟩ := sub_of_slot h1 hi
  exact shC_join_right hr hc

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
theorem proof_feg_env_put {X : Type u} {σ : Cfg 𝔸 S W Fml X} {g g' k z z' : Part 𝔸 W Fml}
    (hz : BigJoin (σ.part g) σ.slots z) (hg : Join g k g') (hz' : Join z k z') :
    BigJoin (σ.part g') σ.slots z' := by
  obtain ⟨R, hR, hgR⟩ := Cfg.take_env hz
  obtain ⟨u, hu, hu'⟩ := join_xchg hgR hz'
  obtain rfl := join_func hu hg
  exact BigJoin.of_take Cfg.env_mem_slots (Cfg.env_others hR) hu'

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
theorem proof_feg_lib_give {X : Type u} {ρ : Cfg 𝔸 S W Fml X} {gL gL' g g' k : Part 𝔸 W Fml}
    (h : BigJoin (ρ.part gL) ρ.slots g) (h' : BigJoin (ρ.part gL') ρ.slots g')
    (hk : Join g' k g) : Join gL' k gL := by
  obtain ⟨R, hR, hgR⟩ := Cfg.take_env h
  obtain ⟨R', hR', hgR'⟩ := Cfg.take_env h'
  obtain rfl : R' = R := BigJoin.func (Cfg.env_others hR') hR
  obtain ⟨u, hu, hu'⟩ := join_xchg hgR' hk
  obtain rfl := join_cancel hu' hgR
  exact hu

theorem proof_feg_unhold {a b : Part 𝔸 W Fml} {ℓ : 𝔸} {c : LCell Fml}
    (h : Join a (cell W ℓ c) b) : ∃ b', Join a (cell W ℓ (c.setHeld false)) b' := by
  have hc3 := (part_join_iff.1 h).2.2.1
  have hex : ∀ m, ∃ o, OJoin (a.2.2.1.val m) ((cell W ℓ (c.setHeld false)).2.2.1.val m) o := by
    intro m
    by_cases hm : m = ℓ
    · subst hm
      have hm3 := hc3 m
      rw [show (cell W m c).2.2.1.val m = some c from FMap.val_single_self m _] at hm3
      rw [show (cell W m (c.setHeld false)).2.2.1.val m = some (c.setHeld false) from
        FMap.val_single_self m _]
      cases ham : a.2.2.1.val m with
      | none => exact ⟨_, OJoin.none_left _⟩
      | some ca =>
        rw [ham] at hm3
        obtain ⟨cb, hcb, -⟩ := OJoin.some_some_iff.1 hm3
        obtain ⟨h1, h2, h3, -, -⟩ := LCell.cjoin_iff.1 hcb
        refine ⟨some (cb.setHeld ca.held), OJoin.some_iff.2 (LCell.cjoin_iff.2
          ⟨h1, h2, h3, ?_, ?_⟩)⟩
        · rintro ⟨-, h'⟩; cases h'
        · simp
    · rw [show (cell W ℓ (c.setHeld false)).2.2.1.val m = none from FMap.val_single_of_ne hm _]
      exact ⟨_, OJoin.none_right _⟩
  choose f hf using hex
  let C : FMap 𝔸 (LCell Fml) :=
    ⟨a.2.2.1.dom ∪ (cell W ℓ (c.setHeld false)).2.2.1.dom, f, fun x => by
      rw [Finset.mem_union, a.2.2.1.hdom, (cell W ℓ (c.setHeld false)).2.2.1.hdom, ne_eq, ne_eq,
        ne_eq, (hf x).eq_none_iff]
      tauto⟩
  exact ⟨(a.1, a.2.1, C, a.2.2.2), part_join_iff.2 ⟨join_emp _, join_emp _, hf, join_emp _⟩⟩

theorem proof_feg_two_slots {ι : Type*} [DecidableEq ι] {f : ι → Part 𝔸 W Fml} {s : Finset ι}
    {z : Part 𝔸 W Fml} (h : BigJoin f s z) {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) :
    ∃ w, Join (f i) (f j) w := by
  obtain ⟨r, hr, hir⟩ := h.take hi
  obtain ⟨r', -, hjr⟩ := hr.take (Finset.mem_erase.2 ⟨hij.symm, hj⟩)
  obtain ⟨w, hw, -⟩ := join_assoc' hir hjr
  exact ⟨w, hw⟩

theorem proof_feg_cell_fml {z : Part 𝔸 W Fml} {ℓ : 𝔸} {c c' : LCell Fml} (h : Sub (cell W ℓ c) z)
    (h' : Sub (cell W ℓ c') z) : c.fml = c'.fml := by
  obtain ⟨cz, e, hc⟩ := cell_sub h
  obtain ⟨cz', e', hc'⟩ := cell_sub h'
  obtain rfl : cz = cz' := Option.some.inj (e.symm.trans e')
  have k1 : cz.fml = c.fml := by
    rcases hc with rfl | ⟨c₀, k1, k2, -, -, -⟩
    · rfl
    · exact k2.trans k1
  have k2 : cz.fml = c'.fml := by
    rcases hc' with rfl | ⟨c₀, k1, k2, -, -, -⟩
    · rfl
    · exact k2.trans k1
  exact k1.symm.trans k2

theorem proof_feg_run_clash {a b w : Part 𝔸 W Fml} (h : Join a b w) {n : 𝔸}
    (ha : n ∈ a.2.2.2.dom) (hb : n ∈ b.2.2.2.dom) : False := by
  obtain ⟨x, hx⟩ := FMap.mem_dom_iff.1 ha
  obtain ⟨y, hy⟩ := FMap.mem_dom_iff.1 hb
  have h4 := (part_join_iff.1 h).2.2.2 n
  rw [hx, hy] at h4
  obtain ⟨c, hc, -⟩ := OJoin.some_some_iff.1 h4
  exact Excl.not_cjoin hc

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml]

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]

variable {Y : Type u} [Nominal 𝔸 Y]

theorem proof_feg_H_free {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] {Y : Type u} [Nominal 𝔸 Y]
    {Q : Type u} {x : LzSt 𝔸 S W Fml Y Q} {m : 𝔸}
    (hm : m ∈ (x.pool.lk.dom \ x.priv).filter fun ℓ =>
      (x.pool.lk.val ℓ).map (fun e => e.2.isHeld) = some false) :
    m ∉ x.priv ∧ ∃ R r, x.pool.lk.val m = some (R, .free r) := by
  obtain ⟨hm1, hm2⟩ := Finset.mem_filter.1 hm
  refine ⟨(Finset.mem_sdiff.1 hm1).2, ?_⟩
  obtain ⟨⟨R, e⟩, he, he'⟩ := Option.map_eq_some_iff.1 hm2
  cases e with
  | free r => exact ⟨R, r, he⟩
  | held => cases he'

theorem proof_feg_give_lz {Q : Type u} {x : LzSt 𝔸 S W Fml Y Q} {gL gL₁ k : Part 𝔸 W Fml}
    (hz : BigJoin (x.pool.part gL) x.pool.slots x.prod) (hj : Join gL₁ k gL)
    (hk : Disjoint (tkn k) x.priv)
    (hsh : ∀ (ℓ : 𝔸) (R : Fml) (r : Part 𝔸 W Fml), x.pool.lk.val ℓ = some (R, .free r) →
      ℓ ∉ x.priv → ∃ i ∈ x.pool.slots, i ≠ Slot.env ∧ ((x.pool.part gL i).2.2.1.val ℓ).isSome)
    (hfr : ∀ ℓ R r, x.pool.lk.val ℓ = some (R, .free r) → ℓ ∉ x.priv →
      ∃ cl : LCell Fml, x.prod.2.2.1.val ℓ = some cl ∧ cl.held = false) :
    ∃ p₁, BigJoin (x.pool.part gL₁) x.pool.slots p₁ ∧ Join p₁ k x.prod ∧
      Join (shown ({ x with prod := p₁ })) k (shown x) := by
  refine proof_feg_give hz hj hk ?_ (fun m hm => ?_) (fun m hm cl hcl => ?_)
  · exact Finset.disjoint_left.2 fun m hm hp => (proof_feg_H_free hm).1 hp
  · obtain ⟨hp, R, r, hl⟩ := proof_feg_H_free hm
    exact hsh m R r hl hp
  · obtain ⟨hp, R, r, hl⟩ := proof_feg_H_free hm
    obtain ⟨cl', h1, h2⟩ := hfr m R r hl hp
    rw [hcl] at h1
    cases h1
    exact h2

end

end SSA.V76b54c82.SC.Pool
