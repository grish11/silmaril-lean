module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyBackHeap.Thms
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolLazyBackAux

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyBackAux
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
  {dz : Z → Tree (thrSigF 𝔸 Fml S).R Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

omit [Infinite 𝔸] in
theorem smul_bind_fz
    (hdz : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ z, dz (π • z) = π • dz z)
    (π : FinPerm 𝔸) (hπ : ∀ a ∈ G, π a = a) (c : Tree (thrSigF 𝔸 Fml S).R Z) :
    π • Tree.bind c dz = Tree.bind (π • c) dz :=
  proof_smul_bind_fz hdz π hπ c

theorem BackLib.supports_pool {Q : Type u}
    (hdz : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ z, dz (π • z) = π • dz z)
    {U Pc D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {o : LibSt 𝔸 S W Fml Y Q} {gE : Part 𝔸 W Fml}
    {x' : LibSt 𝔸 S W Fml Y Q} (hL : BackLib dz U Pc D σ o gE x')
    (ho : Supports (↑D : Set 𝔸) o.pool) (hσ : Supports (↑D : Set 𝔸) σ) (hPc : Pc ⊆ D)
    (hGD : G ⊆ D) :
    Supports (↑D : Set 𝔸) x'.pool :=
  BackLib.proof_supports_pool hdz hL ho hσ hPc hGD

end

end SSA.V76b54c82.SC.Pool
