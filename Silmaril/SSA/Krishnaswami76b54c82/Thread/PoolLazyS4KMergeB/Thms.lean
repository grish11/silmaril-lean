module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4KRet.Thms
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4KMergeB

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KMergeB
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]

theorem BStep.merge_names {X : Type u} {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
    (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    {σ σ₁ σ₁' σ₂ σ₂' : Cfg 𝔸 S W Fml X} {g g₁ g₁' z : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    {l : MvLbl 𝔸 W Fml X} (hb : BStep M sem σ₂ s B N l σ₂')
    (hside' : BigJoin (σ₂'.part g) σ₂'.slots g₁') (hmv : Move sem σ₁ g₁ l σ₁' g₁')
    (hfit₁ : Fits sem σ₁' g₁') (hsp : Split σ σ₁ σ₂) (hside : BigJoin (σ₂.part g) σ₂.slots g₁)
    (hF : FitsAt sem σ g z) (hdz : Disjoint B (supp z.1)) :
    ∃ σ' N' N₀, Step M sem σ g s B N' σ' ∧ Split σ' σ₁' σ₂' ∧ BStep M sem σ₂ s B N₀ l σ₂' ∧
      N₀ ⊆ N ∧ N₀ ⊆ N' ∧ N' ⊆ N₀ ∪ supp z.1 :=
  BStep.proof_merge_names hW hM hb hside' hmv hfit₁ hsp hside hF hdz

theorem mergeMoveOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (Y Z : Type u)
    [Nominal 𝔸 Y] [Nominal 𝔸 Z] : MergeMoveOk M sem Y Z :=
  proof_mergeMoveOk M sem Y Z

end

end SSA.V76b54c82.SC.Pool
