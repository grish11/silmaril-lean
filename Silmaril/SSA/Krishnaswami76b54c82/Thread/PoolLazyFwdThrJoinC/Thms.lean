module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdThrDetachA.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdThrJoin.Thms
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdThrJoinC

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdThrJoinC
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt markHeld stripTok)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt bdPerm tkn)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.Vc314fd3e.SC.Pool (LzSt.noFree)
open _root_.SSA.Ve2a996fe.SC.Pool (BackInv)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

theorem ftj2_without_unjoin {β : Type u} [NomCell 𝔸 β] {A B C : FMap 𝔸 β} {P : Finset 𝔸}
    (h : Join (A.without P) B C) (hB : Disjoint B.dom P) :
    ∃ C' : FMap 𝔸 β, Join A B C' ∧ C'.without P = C :=
  proof_ftj2_without_unjoin h hB

theorem ftj2_cells_unjoin {A B C : FMap 𝔸 (LCell Fml)} {P H : Finset 𝔸}
    (h : Join ((A.without P).mapOn H fun c => c.setHeld true) B C) (hB : Disjoint B.dom P)
    (hHP : Disjoint H P) (hA : ∀ ℓ ∈ H, ∃ c, A.val ℓ = some c ∧ c.held = false) :
    ∃ C' : FMap 𝔸 (LCell Fml), Join A B C' ∧
      (C'.without P).mapOn H (fun c => c.setHeld true) = C :=
  proof_ftj2_cells_unjoin h hB hHP hA

theorem ftj2_shown_unjoin {P H : Finset 𝔸} {a b w : Part 𝔸 W Fml}
    (h : Join (markHeld H (stripTok P a)) b w) (hb : Disjoint (tkn b) P) (hHP : Disjoint H P)
    (hA : ∀ ℓ ∈ H, ∃ c, a.2.2.1.val ℓ = some c ∧ c.held = false) :
    ∃ w', Join a b w' ∧ markHeld H (stripTok P w') = w :=
  proof_ftj2_shown_unjoin h hb hHP hA

theorem ftj2_prod_join {X : Type u} {σ : Cfg 𝔸 S W Fml X} {g z z' xg p p₀ p' pq : Part 𝔸 W Fml}
    {t n : 𝔸} {Q : Fml} {c c' : Tree (thrSigF 𝔸 Fml S).R X}
    (hz : BigJoin (σ.part g) σ.slots z) (ht : σ.pool.val t = some (c, p))
    (hj : Join p₀ (hdl W n Q) p) (hj' : Join p₀ pq p') (hz' : Join z' (hdl W n Q) z)
    (hxg : Join z' pq xg) :
    BigJoin ((σ.setThr t c' p').part g) (σ.setThr t c' p').slots xg :=
  proof_ftj2_prod_join hz ht hj hj' hz' hxg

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

theorem ftj2_thr {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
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
    θ a = ((bdPerm pre)⁻¹ * θ) a :=
  proof_ftj2_thr hat hI hs hj0

theorem ftj2_tbl {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {D : Finset 𝔸} {σr : Cfg 𝔸 S W Fml Zr}
    {ρ : Cfg 𝔸 S W Fml Y} {ga : Part 𝔸 W Fml} {o : LibSt 𝔸 S W Fml Y E.Q}
    {Dl : Finset 𝔸} {σl : Cfg 𝔸 S W Fml Z}
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x (D, σr, (ρ, ga, o)) (Dl, σl, Sum.inl x))
    {a : 𝔸} {Q₀ : Fml} {pq : Part 𝔸 W Fml} (hth : σr.th.val a = some (Q₀, .stopped pq))
    (hC : θ a ∉ (bdPerm pre • x.pool).th.dom) :
    σl.th.val (θ a) = some (θ • Q₀, .stopped (θ • pq)) ∧ θ a ∉ x.park.2.1.dom :=
  proof_ftj2_tbl hat hth hC

theorem ftj2_notMem {pre : List (𝔸 × 𝔸)} {Q : Type u} {x : LzSt 𝔸 S W Fml Y Q} {n : 𝔸}
    (h : x.pool.th.val ((bdPerm pre)⁻¹ n) = none) : n ∉ (bdPerm pre • x.pool).th.dom :=
  proof_ftj2_notMem h

end

end SSA.V76b54c82.SC.Pool
