module

public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBack.Thms
public import Silmaril.SSA.KrishnaswamiStageInvariant.Thread.PoolLazyS4Frame.Defs

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KCarryC
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.Vcf4d4394.SC.Pool (RawChain)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Z]

def CCNoCell (sem : Fml → Set (Part 𝔸 W Fml)) (L : Cfg 𝔸 S W Fml Z) (g₀ : Part 𝔸 W Fml)
    (ℓ : 𝔸) : Prop :=
  ∀ (σ' : Cfg 𝔸 S W Fml Z) (g' : Part 𝔸 W Fml), RawChain sem L g₀ σ' g' → ℓ ∉ g'.2.2.1.dom

def CCNoHdl (sem : Fml → Set (Part 𝔸 W Fml)) (L : Cfg 𝔸 S W Fml Z) (g₀ : Part 𝔸 W Fml)
    (a : 𝔸) : Prop :=
  ∀ (σ' : Cfg 𝔸 S W Fml Z) (g' : Part 𝔸 W Fml), RawChain sem L g₀ σ' g' → a ∉ g'.2.1.dom

def CCLk (sem : Fml → Set (Part 𝔸 W Fml)) (θ : FinPerm 𝔸) (L : Cfg 𝔸 S W Fml Z)
    (g₀ : Part 𝔸 W Fml) (σ : Cfg 𝔸 S W Fml X) (σl : Cfg 𝔸 S W Fml Z) : Prop :=
  ∀ n, σl.lk.val (θ n) = (σ.lk.val n).map (fun e => θ • e) ∨ σ.lk.val n = none ∨
    CCNoCell sem L g₀ (θ n)

def CCTh (sem : Fml → Set (Part 𝔸 W Fml)) (θ : FinPerm 𝔸) (L : Cfg 𝔸 S W Fml Z)
    (g₀ : Part 𝔸 W Fml) (σ : Cfg 𝔸 S W Fml X) (σl : Cfg 𝔸 S W Fml Z) : Prop :=
  ∀ a, σl.th.val (θ a) = (σ.th.val a).map (fun e => θ • e) ∨ σ.th.val a = none ∨
    CCNoHdl sem L g₀ (θ a)

end

end SSA.V7f394f5c.SC.Pool
