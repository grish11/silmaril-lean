module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdEnvCut.Defs
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdEnvERest.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdEnvOld.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdW.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdEnvCut
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_fwdEnvOldAfterOk_of {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {Jr : Zr → Part 𝔸 W Fml → Prop}
    (hQ : FeoAfterAt (fun l₀ => l₀ = .quiet) M sem E own G Rs F τz d Jr)
    (hN : FeoAfterAt (fun l₀ => ∃ lab, l₀ = .node lab) M sem E own G Rs F τz d Jr) :
    FwdEnvOldAfterOk M sem E own G Rs F τz d Jr := by
  intro H θ pre gh x D σr σr' q q' B N lb l₀ z l acc hat hfit hrel
  cases hrel with
  | quiet => exact hQ H θ pre gh x D σr σr' q q' B N _ _ z l acc rfl hat hfit .quiet
  | node lab => exact hN H θ pre gh x D σr σr' q q' B N _ _ z l acc ⟨lab, rfl⟩ hat hfit (.node lab)
  | cont t p o h => exact absurd h (by intro h; cases h)

end

end SSA.V7f394f5c.SC.Pool
