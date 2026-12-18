module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdThrDetachA.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdThrJoin.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdThrJoinC
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt)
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

end

end SSA.V7f394f5c.SC.Pool
