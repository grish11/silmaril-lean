module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdThrDetachA.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdThrJoin.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdThrJoinC
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt markHeld stripTok)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt bdPerm tkn tkn_subset_of_join)
open _root_.SSA.V35c1ddb8.SC.Pool (tkn_subset_of_supports)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.V6807f849.SC.Pool (tkn_hdl)
open _root_.SSA.Vc314fd3e.SC.Pool (LzSt.noFree)
open _root_.SSA.Ve2a996fe.SC.Pool (BackInv)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

theorem proof_ftj2_without_unjoin {β : Type u} [NomCell 𝔸 β] {A B C : FMap 𝔸 β} {P : Finset 𝔸}
    (h : Join (A.without P) B C) (hB : Disjoint B.dom P) :
    ∃ C' : FMap 𝔸 β, Join A B C' ∧ C'.without P = C := by
  have hex : ∀ a, ∃ c, OJoin (A.val a) (B.val a) c ∧ (if a ∈ P then none else c) = C.val a := by
    intro a
    have ha := FMap.join_iff.1 h a
    by_cases hP : a ∈ P
    · have hb : B.val a = none := FMap.val_eq_none (fun hm => Finset.disjoint_left.1 hB hm hP)
      refine ⟨A.val a, by rw [hb]; exact OJoin.none_right _, ?_⟩
      simp only [FMap.without, hP, ite_true] at ha ⊢
      rw [hb] at ha
      exact (OJoin.none_left_iff.1 ha).symm
    · simp only [FMap.without, hP, ite_false] at ha ⊢
      exact ⟨C.val a, ha, rfl⟩
  choose f hf1 hf2 using hex
  refine ⟨⟨A.dom ∪ B.dom, f, fun x => ?_⟩, hf1, FMap.ext_val (funext fun a => hf2 a)⟩
  rw [Finset.mem_union, A.hdom, B.hdom, ne_eq, ne_eq, ne_eq, (hf1 x).eq_none_iff]
  tauto

theorem proof_ftj2_cells_unjoin {A B C : FMap 𝔸 (LCell Fml)} {P H : Finset 𝔸}
    (h : Join ((A.without P).mapOn H fun c => c.setHeld true) B C) (hB : Disjoint B.dom P)
    (hHP : Disjoint H P) (hA : ∀ ℓ ∈ H, ∃ c, A.val ℓ = some c ∧ c.held = false) :
    ∃ C' : FMap 𝔸 (LCell Fml), Join A B C' ∧
      (C'.without P).mapOn H (fun c => c.setHeld true) = C := by
  have hex : ∀ a, ∃ c, OJoin (A.val a) (B.val a) c ∧
      (if a ∈ H then ((if a ∈ P then none else c).map fun c => c.setHeld true)
        else (if a ∈ P then none else c)) = C.val a := by
    intro a
    have ha := FMap.join_iff.1 h a
    by_cases hH : a ∈ H
    · have hP : a ∉ P := Finset.disjoint_left.1 hHP hH
      obtain ⟨c, hc, hch⟩ := hA a hH
      simp only [FMap.mapOn, FMap.without, hH, hP, ite_true, ite_false, hc] at ha ⊢
      cases hb : B.val a with
      | none =>
        rw [hb] at ha
        exact ⟨some c, OJoin.none_right _, (OJoin.none_right_iff.1 ha).symm⟩
      | some b =>
        rw [hb] at ha
        obtain ⟨d, hd, hC⟩ := OJoin.some_some_iff.1 ha
        obtain ⟨h1, h2, h3, h4, h5⟩ := LCell.cjoin_iff.1 hd
        have hbh : b.held = false := by
          cases hb' : b.held
          · rfl
          · exact (h4 ⟨rfl, hb'⟩).elim
        refine ⟨some (d.setHeld false), OJoin.some_iff.2 (LCell.cjoin_iff.2 ⟨h1, h2, h3, ?_, ?_⟩), ?_⟩
        · rintro ⟨hc', -⟩
          rw [hch] at hc'
          cases hc'
        · simp [hch, hbh]
        · rw [hC]
          refine congrArg some (LCell.ext rfl ?_ rfl)
          simp only [LCell.setHeld_held]
          rw [h5]
          simp
    · simp only [FMap.mapOn, FMap.without, hH, ite_false] at ha ⊢
      by_cases hP : a ∈ P
      · have hb : B.val a = none := FMap.val_eq_none (fun hm => Finset.disjoint_left.1 hB hm hP)
        simp only [hP, ite_true] at ha ⊢
        rw [hb] at ha
        refine ⟨A.val a, by rw [hb]; exact OJoin.none_right _, (OJoin.none_left_iff.1 ha).symm⟩
      · simp only [hP, ite_false] at ha ⊢
        exact ⟨C.val a, ha, rfl⟩
  choose f hf1 hf2 using hex
  refine ⟨⟨A.dom ∪ B.dom, f, fun x => ?_⟩, hf1, FMap.ext_val (funext fun a => ?_)⟩
  · rw [Finset.mem_union, A.hdom, B.hdom, ne_eq, ne_eq, ne_eq, (hf1 x).eq_none_iff]
    tauto
  · exact hf2 a

theorem proof_ftj2_shown_unjoin {P H : Finset 𝔸} {a b w : Part 𝔸 W Fml}
    (h : Join (markHeld H (stripTok P a)) b w) (hb : Disjoint (tkn b) P) (hHP : Disjoint H P)
    (hA : ∀ ℓ ∈ H, ∃ c, a.2.2.1.val ℓ = some c ∧ c.held = false) :
    ∃ w', Join a b w' ∧ markHeld H (stripTok P w') = w := by
  obtain ⟨j1, j2, j3, j4⟩ := part_join_iff.1 h
  have hb1 : Disjoint b.2.1.dom P :=
    hb.mono_left (Finset.subset_union_left.trans Finset.subset_union_left)
  have hb2 : Disjoint b.2.2.1.dom P :=
    hb.mono_left (Finset.subset_union_right.trans Finset.subset_union_left)
  have hb3 : Disjoint b.2.2.2.dom P := hb.mono_left Finset.subset_union_right
  obtain ⟨C1, k1, e1⟩ := proof_ftj2_without_unjoin (A := a.2.1) j2 hb1
  obtain ⟨C2, k2, e2⟩ := proof_ftj2_cells_unjoin (A := a.2.2.1) j3 hb2 hHP hA
  obtain ⟨C3, k3, e3⟩ := proof_ftj2_without_unjoin (A := a.2.2.2) j4 hb3
  refine ⟨(w.1, C1, C2, C3), part_join_iff.2 ⟨j1, k1, k2, k3⟩, ?_⟩
  show ((w.1, C1.without P, (C2.without P).mapOn H fun c => c.setHeld true, C3.without P) :
    Part 𝔸 W Fml) = w
  rw [e1, e2, e3]

theorem proof_ftj2_prod_join {X : Type u} {σ : Cfg 𝔸 S W Fml X} {g z z' xg p p₀ p' pq : Part 𝔸 W Fml}
    {t n : 𝔸} {Q : Fml} {c c' : Tree (thrSigF 𝔸 Fml S).R X}
    (hz : BigJoin (σ.part g) σ.slots z) (ht : σ.pool.val t = some (c, p))
    (hj : Join p₀ (hdl W n Q) p) (hj' : Join p₀ pq p') (hz' : Join z' (hdl W n Q) z)
    (hxg : Join z' pq xg) :
    BigJoin ((σ.setThr t c' p').part g) (σ.setThr t c' p').slots xg := by
  obtain ⟨R, hR, hpR⟩ := Cfg.take_thr hz ht

  obtain ⟨u, hu, huz⟩ := join_xchg hj hpR
  obtain rfl : u = z' := join_cancel huz hz'

  obtain ⟨v, hv, hR'⟩ := join_xchg hu hxg
  obtain rfl := join_func hv hj'
  have hts : Slot.thr t ∈ σ.slots := Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht)
  rw [Cfg.part_setThr, Cfg.slots_setThr, Finset.insert_eq_of_mem hts]
  exact BigJoin.replace hts hR hR'

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y}

theorem proof_ftj2_thr {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {D : Finset 𝔸} {σr : Cfg 𝔸 S W Fml Zr}
    {ρ : Cfg 𝔸 S W Fml Y} {ga : Part 𝔸 W Fml} {o : LibSt 𝔸 S W Fml Y E.Q}
    {Dl : Finset 𝔸} {σl : Cfg 𝔸 S W Fml Z}
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x (D, σr, (ρ, ga, o)) (Dl, σl, Sum.inl x))
    (hI : BackInv (Q := E.Q) sem own G gh Dl σl (LzSt.noFree x) ((Env.liberal M sem E F).part x.env)
      (E.part x.env.env))
    {s a : 𝔸} {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .join, a⟩ → Tree (thrSigF 𝔸 Fml S).R Y}
    {pp p₀ : Part 𝔸 W Fml} {Q₀ : Fml}
    (hs : ρ.pool.val s = some (Tree.node ⟨.inr .join, a⟩ κ, pp)) (hj0 : Join p₀ (hdl W a Q₀) pp) :
    x.pool.pool.val (((bdPerm pre)⁻¹ * θ) s) = some (Tree.node ⟨.inr .join, ((bdPerm pre)⁻¹ * θ) a⟩
      (fun r => ((bdPerm pre)⁻¹ * θ) • κ (((bdPerm pre)⁻¹ * θ)⁻¹ • r)),
      ((bdPerm pre)⁻¹ * θ) • pp) ∧
    Join (((bdPerm pre)⁻¹ * θ) • p₀) (hdl W (((bdPerm pre)⁻¹ * θ) a) (((bdPerm pre)⁻¹ * θ) • Q₀))
      (((bdPerm pre)⁻¹ * θ) • pp) ∧
    ((bdPerm pre)⁻¹ * θ) a ∈ tkn x.prod ∧
    bdPerm pre (((bdPerm pre)⁻¹ * θ) a) = ((bdPerm pre)⁻¹ * θ) a ∧
    θ a = ((bdPerm pre)⁻¹ * θ) a := by
  set bd : FinPerm 𝔸 := bdPerm pre with hbd
  set μ : FinPerm 𝔸 := bd⁻¹ * θ with hμ
  have hbdμ : bd * μ = θ := by rw [hμ, mul_inv_cancel_left]
  have hplx : bd • x.pool.pool = θ • ρ.pool := hat.rest.pool.symm
  have hxpool : x.pool.pool = μ • ρ.pool := by
    rw [hμ, mul_smul, ← hplx, inv_smul_smul]
  have htx : x.pool.pool.val (μ s) =
      some (Tree.node ⟨.inr .join, μ a⟩ (fun r => μ • κ (μ⁻¹ • r)), μ • pp) := by
    rw [hxpool]; exact Cfg.pool_smul_node μ hs
  have hjμ : Join (μ • p₀) (hdl W (μ a) (μ • Q₀)) (μ • pp) := by
    have := NomSepAlg.join_smul μ hj0
    rwa [smul_hdl] at this
  obtain ⟨Fr, -, hjFr⟩ := Cfg.take_thr hI.prodOk htx
  have hmem : μ a ∈ tkn x.prod :=
    tkn_subset_of_join hjFr (tkn_subset_of_join (join_comm hjμ) (by rw [tkn_hdl]; simp))
  have hbda : bd (μ a) = μ a :=
    hat.proph.fix (tkn_subset_of_supports hI.seenProd hmem)
      (Finset.disjoint_left.1 hI.tkWait hmem)
  have hθa : θ a = μ a := by rw [← hbdμ, FinPerm.mul_apply, hbda]
  exact ⟨htx, hjμ, hmem, hbda, hθa⟩

theorem proof_ftj2_tbl {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {D : Finset 𝔸} {σr : Cfg 𝔸 S W Fml Zr}
    {ρ : Cfg 𝔸 S W Fml Y} {ga : Part 𝔸 W Fml} {o : LibSt 𝔸 S W Fml Y E.Q}
    {Dl : Finset 𝔸} {σl : Cfg 𝔸 S W Fml Z}
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x (D, σr, (ρ, ga, o)) (Dl, σl, Sum.inl x))
    {a : 𝔸} {Q₀ : Fml} {pq : Part 𝔸 W Fml} (hth : σr.th.val a = some (Q₀, .stopped pq))
    (hC : θ a ∉ (bdPerm pre • x.pool).th.dom) :
    σl.th.val (θ a) = some (θ • Q₀, .stopped (θ • pq)) ∧ θ a ∉ x.park.2.1.dom := by
  have hthθ : (θ • σr.toTbl).th.val (θ a) = some (θ • (Q₀, ThrE.stopped pq)) :=
    FMap.smul_val_of_some θ hth
  have hT : (θ • σr.toTbl).th.val (θ a) = _ := hat.tbl.th (θ a)
  rw [hthθ, ite_eq_right hC] at hT
  by_cases hpk : θ a ∈ (∅ : Finset 𝔸) ∨ θ a ∈ x.park.2.1.dom
  · rw [ite_eq_left hpk] at hT
    cases hT
  · rw [ite_eq_right hpk] at hT
    exact ⟨hT.symm, fun h => hpk (Or.inr h)⟩

theorem proof_ftj2_notMem {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
    {pre : List (𝔸 × 𝔸)} {Q : Type u} {x : LzSt 𝔸 S W Fml Y Q} {n : 𝔸}
    (h : x.pool.th.val ((bdPerm pre)⁻¹ n) = none) : n ∉ (bdPerm pre • x.pool).th.dom := by
  intro hm
  obtain ⟨v, hv⟩ := FMap.mem_dom_iff.1 hm
  have h1 : (bdPerm pre • x.pool.th).val n = none := by
    rw [FMap.smul_val, h]
    rfl
  exact absurd (h1.symm.trans hv) (by simp)

end

end SSA.V76b54c82.SC.Pool
