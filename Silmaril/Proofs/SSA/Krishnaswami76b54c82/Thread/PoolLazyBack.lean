module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyBack.Defs

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyBack
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.Ve2a996fe.SC.Pool (BackInv)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

variable {M : Machine 𝔸 S W}

theorem LzBack.proof_iff {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {E : SSA.Pool.Env 𝔸 W Fml Y}
    [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop} {dz : Z → Tree (thrSigF 𝔸 Fml S).R Y} {own : W → Finset 𝔸} {G : Finset 𝔸}
    {bs : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {g : Part 𝔸 W Fml}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q} :
    LzBack M sem E F dz own G bs gh D σ g x D' σ' x' ↔
      LzBackT M sem E F dz bs gh D σ g x D' σ' x' ∧
        BackInv sem own G gh D σ x ((Env.liberal M sem E F).part x.env)
          (E.part x.env.env) :=
  ⟨fun ⟨pre, a, b, c, d, e, i, h, k, l⟩ => ⟨⟨pre, a, b, c, d, e, h, k, l⟩, i⟩,
    fun ⟨⟨pre, a, b, c, d, e, h, k, l⟩, i⟩ => ⟨pre, a, b, c, d, e, i, h, k, l⟩⟩

end

end SSA.V76b54c82.SC.Pool
