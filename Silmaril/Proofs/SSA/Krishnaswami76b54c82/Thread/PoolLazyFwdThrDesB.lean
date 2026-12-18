module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdThrDesA.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdThrDesB
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt markHeld stripTok)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt bdPerm tkn)
open _root_.SSA.V35c1ddb8.SC.Pool (tkn_subset_of_supports)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.V6807f849.SC.Pool (mem_tkn_cell stripTok_eq_of_disjoint stripTok_join
  stripTok_of_disjoint sub_of_slot tkn_cell tkn_mono unstrip_join)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

theorem proof_fty2_markHeld_join {H : Finset 𝔸} {a e b : Part 𝔸 W Fml} (h : Join a e b)
    (he : ∀ m ∈ H, e.2.2.1.val m = none) : Join (markHeld H a) e (markHeld H b) := by
  obtain ⟨j1, j2, j3, j4⟩ := part_join_iff.1 h
  refine part_join_iff.2 ⟨j1, j2, fun m => ?_, j4⟩
  have hm3 := j3 m
  show OJoin (if m ∈ H then (a.2.2.1.val m).map _ else a.2.2.1.val m) (e.2.2.1.val m)
    (if m ∈ H then (b.2.2.1.val m).map _ else b.2.2.1.val m)
  by_cases hm : m ∈ H
  · rw [ite_eq_left hm, ite_eq_left hm, he m hm]
    rw [he m hm] at hm3
    rw [OJoin.none_right_iff.1 hm3]
    exact OJoin.none_right _
  · rw [ite_eq_right hm, ite_eq_right hm]
    exact hm3

theorem proof_fty2_unmark_at {c : LCell Fml} {y z : Option (LCell Fml)}
    (h : OJoin (some (c.setHeld true)) y z) (hc : c.held = false) :
    ∃ e : LCell Fml, z = some e ∧ e.held = true ∧ OJoin (some c) y (some (e.setHeld false)) := by
  cases y with
  | none =>
    have hz : z = some (c.setHeld true) := OJoin.none_right_iff.1 h
    refine ⟨c.setHeld true, hz, rfl, ?_⟩
    show some ((c.setHeld true).setHeld false) = some c
    congr 1
    exact LCell.ext rfl hc.symm rfl
  | some d =>
    obtain ⟨e, he, rfl⟩ := OJoin.some_some_iff.1 h
    obtain ⟨h1, h2, h3, h4, h5⟩ := he
    have hd : d.held = false := by
      cases hdh : d.held
      · rfl
      · exact (h4 ⟨rfl, hdh⟩).elim
    refine ⟨e, rfl, by rw [h5]; rfl, ?_⟩
    refine ⟨h1, h2, h3, ?_, ?_⟩
    · rintro ⟨hc', -⟩
      rw [hc] at hc'
      cases hc'
    · show false = (c.held || d.held)
      rw [hc, hd]
      rfl

theorem proof_fty2_unmark {H : Finset 𝔸} {a b w : FMap 𝔸 (LCell Fml)}
    (h : Join (a.mapOn H fun c => c.setHeld true) b w)
    (hH : ∀ m ∈ H, ∃ c, a.val m = some c ∧ c.held = false) :
    Join a b (w.mapOn H fun c => c.setHeld false) ∧
      (w.mapOn H fun c => c.setHeld false).mapOn H (fun c => c.setHeld true) = w := by
  have key : ∀ m ∈ H, ∃ e : LCell Fml, w.val m = some e ∧ e.held = true ∧
      OJoin (a.val m) (b.val m) (some (e.setHeld false)) := by
    intro m hm
    obtain ⟨c, hc, hcf⟩ := hH m hm
    have hm' : OJoin (if m ∈ H then (a.val m).map (fun c => c.setHeld true) else a.val m)
      (b.val m) (w.val m) := h m
    rw [ite_eq_left hm, hc] at hm'
    rw [hc]
    exact proof_fty2_unmark_at hm' hcf
  refine ⟨fun m => ?_, FMap.ext_val (funext fun m => ?_)⟩
  · show OJoin (a.val m) (b.val m) (if m ∈ H then (w.val m).map _ else w.val m)
    by_cases hm : m ∈ H
    · obtain ⟨e, he, -, hj⟩ := key m hm
      rw [ite_eq_left hm, he]
      exact hj
    · rw [ite_eq_right hm]
      have hm' : OJoin (if m ∈ H then (a.val m).map (fun c => c.setHeld true) else a.val m)
        (b.val m) (w.val m) := h m
      rwa [ite_eq_right hm] at hm'
  · show (if m ∈ H then ((if m ∈ H then (w.val m).map _ else w.val m)).map _
      else (if m ∈ H then (w.val m).map _ else w.val m)) = w.val m
    by_cases hm : m ∈ H
    · obtain ⟨e, he, heh, -⟩ := key m hm
      rw [ite_eq_left hm, ite_eq_left hm, he]
      show some ((e.setHeld false).setHeld true) = some e
      congr 1
      exact LCell.ext rfl heh.symm rfl
    · rw [ite_eq_right hm, ite_eq_right hm]

theorem proof_fty2_take_prod {P H : Finset 𝔸} {A r w : Part 𝔸 W Fml}
    (h : Join (markHeld H (stripTok P A)) r w) (hr : Disjoint (tkn r) P) (hHP : Disjoint H P)
    (hH : ∀ m ∈ H, ∃ c, A.2.2.1.val m = some c ∧ c.held = false) :
    ∃ xg : Part 𝔸 W Fml, Join A r xg ∧ markHeld H (stripTok P xg) = w := by
  obtain ⟨j1, j2, j3, j4⟩ := part_join_iff.1 h
  have hH' : ∀ m ∈ H, ∃ c, (A.2.2.1.without P).val m = some c ∧ c.held = false := by
    intro m hm
    obtain ⟨c, hc, hcf⟩ := hH m hm
    refine ⟨c, ?_, hcf⟩
    show (if m ∈ P then none else A.2.2.1.val m) = some c
    rw [ite_eq_right (Finset.disjoint_left.1 hHP hm)]
    exact hc
  obtain ⟨u1, u2⟩ := proof_fty2_unmark (H := H) (a := A.2.2.1.without P) j3 hH'
  set w₁ : Part 𝔸 W Fml := (w.1, w.2.1, w.2.2.1.mapOn H (fun c => c.setHeld false), w.2.2.2)
    with hw₁
  have hsr : stripTok P r = r := stripTok_of_disjoint hr
  have hj₁ : Join (stripTok P A) (stripTok P r) w₁ := by
    rw [hsr]
    exact part_join_iff.2 ⟨j1, j2, u1, j4⟩
  have hrn : ∀ m ∈ P, r.2.1.val m = none ∧ r.2.2.1.val m = none ∧ r.2.2.2.val m = none := by
    intro m hm
    have hnt : m ∉ tkn r := fun h' => Finset.disjoint_left.1 hr h' hm
    refine ⟨FMap.val_eq_none fun h' => hnt ?_, FMap.val_eq_none fun h' => hnt ?_,
      FMap.val_eq_none fun h' => hnt ?_⟩ <;> simp [tkn, h']
  obtain ⟨xg, hxg, hs⟩ := unstrip_join (X := A) hj₁ fun m hm => by
    obtain ⟨e1, e2, e3⟩ := hrn m hm
    rw [e1, e2, e3]
    exact ⟨OJoin.none_right _, OJoin.none_right _, OJoin.none_right _⟩
  refine ⟨xg, hxg, ?_⟩
  rw [hs]
  show (w.1, w.2.1, (w.2.2.1.mapOn H (fun c => c.setHeld false)).mapOn H
    (fun c => c.setHeld true), w.2.2.2) = w
  rw [u2]

theorem proof_fty2_shown_split {P H : Finset 𝔸} {A g : Part 𝔸 W Fml} {n : 𝔸} {c : LCell Fml}
    (h : Join A (cell W n c) g) (hnP : n ∉ P) (hnH : n ∉ H) :
    Join (markHeld H (stripTok P A)) (cell W n c) (markHeld H (stripTok P g)) := by
  have h1 := stripTok_join (P := P) h
  rw [stripTok_eq_of_disjoint (p := cell W n c) (by
    rw [tkn_cell]; exact Finset.disjoint_singleton_left.2 hnP)] at h1
  refine proof_fty2_markHeld_join h1 fun m hm => FMap.val_eq_none fun h' => ?_
  have hmt : m ∈ tkn (cell W n c) := mem_tkn_cell h'
  rw [tkn_cell, Finset.mem_singleton] at hmt
  exact hnH (hmt ▸ hm)

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_fty2_fix {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {D : Finset 𝔸} {σr : Cfg 𝔸 S W Fml Zr} {ρ : Cfg 𝔸 S W Fml Y} {ga : Part 𝔸 W Fml}
    {o : LibSt 𝔸 S W Fml Y E.Q} {Dl : Finset 𝔸} {σl : Cfg 𝔸 S W Fml Z}
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh y (D, σr, (ρ, ga, o)) (Dl, σl, Sum.inl y))
    {s ℓ : 𝔸} {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .destroy, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R Y}
    {p p₀ : Part 𝔸 W Fml} {R : Fml}
    (hs : ρ.pool.val s = some (Tree.node ⟨.inr .destroy, ℓ⟩ κ, p))
    (hj : Join p₀ (cell W ℓ (LCell.full false R)) p) :
    bdPerm pre (θ ℓ) = θ ℓ ∧ ((bdPerm pre)⁻¹ * θ) ℓ = θ ℓ ∧ θ ℓ ∈ tkn y.prod ∧
      y.pool.pool.val (((bdPerm pre)⁻¹ * θ) s) = some (Tree.node ⟨.inr .destroy, θ ℓ⟩
        (fun r => ((bdPerm pre)⁻¹ * θ) • κ (((bdPerm pre)⁻¹ * θ)⁻¹ • r)),
        ((bdPerm pre)⁻¹ * θ) • p) := by
  set π : FinPerm 𝔸 := bdPerm pre with hπ
  set μ : FinPerm 𝔸 := π⁻¹ * θ with hμ
  have hπμ : π * μ = θ := by rw [hμ, mul_inv_cancel_left]
  have hpool : ρ.pool ≠ FMap.empty := fun h => by
    have hm := FMap.mem_dom_of_eq_some hs
    rw [h] at hm
    simp [FMap.empty] at hm
  obtain ⟨-, hI⟩ := hat.ftb_inv hpool
  have hpl : π • y.pool.pool = θ • ρ.pool := hat.rest.pool.symm
  have hxpool : y.pool.pool = μ • ρ.pool := by
    rw [hμ, mul_smul, ← hpl, inv_smul_smul]
  have htx : y.pool.pool.val (μ s) = some (Tree.node ⟨.inr .destroy, μ ℓ⟩
      (fun r => μ • κ (μ⁻¹ • r)), μ • p) := by
    rw [hxpool]; exact Cfg.pool_smul_node μ hs
  have hpo : BigJoin (y.pool.part ((Env.liberal M sem E F).part y.env)) y.pool.slots y.prod :=
    hI.prodOk
  have hsub : Sub (μ • p) y.prod := by
    have := sub_of_slot hpo (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some htx))
    rwa [Cfg.part_thr_of htx] at this
  have hjl : Join (μ • p₀) (cell W (μ ℓ) (LCell.full false (μ • R))) (μ • p) := by
    have := NomSepAlg.join_smul μ hj
    rwa [smul_cell] at this
  have hmem : μ ℓ ∈ tkn y.prod := by
    refine tkn_mono (Sub.trans (Sub.of_join_right hjl) hsub) ?_
    rw [tkn_cell]; exact Finset.mem_singleton_self _
  have hseen : μ ℓ ∈ y.seen := tkn_subset_of_supports hI.seenProd hmem
  have hwait : μ ℓ ∉ y.wait := Finset.disjoint_left.1 hI.tkWait hmem
  have hfix : π (μ ℓ) = μ ℓ := hat.proph.fix hseen hwait
  have hθ : θ ℓ = μ ℓ := by rw [← hπμ, FinPerm.mul_apply, hfix]
  refine ⟨by rw [hθ]; exact hfix, hθ.symm, hθ ▸ hmem, ?_⟩
  rw [hθ]
  exact htx

end

end SSA.V76b54c82.SC.Pool
