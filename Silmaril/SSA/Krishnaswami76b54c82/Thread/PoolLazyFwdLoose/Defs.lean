module

public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBack.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdLoose
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.V2a3fbcd1.SC.Pool (tkn)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

def Loose (sem : Fml → Set (Part 𝔸 W Fml)) (σ : Cfg 𝔸 S W Fml X) (g : Part 𝔸 W Fml)
    (A : Finset 𝔸) : Prop :=
  ∀ i ∈ σ.slots, ∀ (n : 𝔸) (Q : Fml), (σ.part g i).2.2.2.val n = some ⟨Q⟩ → σ.th.val n = none →
    ∀ p ∈ sem Q, Disjoint (tkn p) A

def LooseW (sem : Fml → Set (Part 𝔸 W Fml)) (T : Tbl 𝔸 W Fml) (z : Part 𝔸 W Fml)
    (A : Finset 𝔸) : Prop :=
  ∀ (n : 𝔸) (Q : Fml), z.2.2.2.val n = some ⟨Q⟩ → T.th.val n = none →
    ∀ p ∈ sem Q, Disjoint (tkn p) A

end

end SSA.V76b54c82.SC.Pool
