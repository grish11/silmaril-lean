module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdThrDesA.Thms
import Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdThrDesB

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdThrDesB
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt bdPerm tkn)
open _root_.SSA.V4648594c.SC.Pool (BkGh)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem fty2_fix {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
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
        ((bdPerm pre)⁻¹ * θ) • p) :=
  proof_fty2_fix hat hs hj

end

end SSA.V7f394f5c.SC.Pool
