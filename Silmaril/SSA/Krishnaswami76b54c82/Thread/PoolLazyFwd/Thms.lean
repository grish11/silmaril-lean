module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwd.Defs
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwd

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwd
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem PreLink.of_mem {θ : FinPerm 𝔸} {pre pre' : List (𝔸 × 𝔸)} {start : Prop}
    {Dr Dl : Finset 𝔸} (h : ∀ b ∈ pre', b ∈ pre) : PreLink θ pre pre' start Dr Dl :=
  PreLink.proof_of_mem h

theorem PreLink.mono {θ : FinPerm 𝔸} {pre₀ pre pre' : List (𝔸 × 𝔸)} {start : Prop}
    {Dr Dl : Finset 𝔸} (h : PreLink θ pre pre' start Dr Dl) (hs : ∀ b ∈ pre, b ∈ pre₀) :
    PreLink θ pre₀ pre' start Dr Dl :=
  PreLink.proof_mono h hs

theorem PreLink.refl {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {start : Prop} {Dr Dl : Finset 𝔸} :
    PreLink θ pre pre start Dr Dl :=
  PreLink.proof_refl

/-- Transport knowledge across a link and identify the real names of retained pairs. -/
theorem PreKn.keep {θ θ' : FinPerm 𝔸} {pre pre' : List (𝔸 × 𝔸)} {start : Prop}
    {Dr Dr' Dl Dl' : Finset 𝔸} (h : PreKn θ pre Dr Dl) (hl : PreLink θ pre pre' start Dr Dl)
    (hag : ∀ a ∈ Dr, θ a ∈ Dl → θ' a = θ a) (hr : Dr ⊆ Dr') (hll : Dl ⊆ Dl') :
    PreKn θ' pre' Dr' Dl' ∧ ∀ b ∈ pre', b ∈ pre → θ'⁻¹ b.2 = θ⁻¹ b.2 :=
  PreKn.proof_keep h hl hag hr hll

theorem fwdMoveOk_of {M : Machine 𝔸 S W} {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {Jr : Zr → Part 𝔸 W Fml → Prop}
    (hE : FwdMoveEnvOk M sem E own G Rs F τz d Jr)
    (hT : FwdMoveThrOk M sem E own G Rs F τz d Jr)
    (hC : FwdMoveContOk M sem E own G Rs F τz d Jr) :
    FwdMoveOk M sem E own G Rs F τz d Jr :=
  proof_fwdMoveOk_of hE hT hC

end

end SSA.V76b54c82.SC.Pool
