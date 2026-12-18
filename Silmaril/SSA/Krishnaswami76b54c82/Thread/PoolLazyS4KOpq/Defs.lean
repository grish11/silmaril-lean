module

public import Silmaril.SSA.KrishnaswamiStageInvariant.Thread.PoolLazyS4Inv.Defs

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KOpq
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt LibSt.start)
open _root_.SSA.V79f482db.SC.Pool (Env.roundEnv)
open _root_.SSA.Vcf4d4394.SC.Pool (roundF)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  {M : Machine 𝔸 S W} {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]

def OpqThrOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (F : E.Q → Prop) : Prop :=
  NomSepAlg.W1 𝔸 W →
  ∀ (σ₂ ρ B σ₂' : Cfg 𝔸 S W Fml Y) (gB g₁ g₁' : Part 𝔸 W Fml) (o : LibSt 𝔸 S W Fml Y E.Q)
    (s : 𝔸) (Bn N : Finset 𝔸) (l₀ : MvLbl 𝔸 W Fml Y),
    Split σ₂ ρ B → BigJoin (B.part ((Env.liberal M sem E F).part o)) B.slots gB →
    BigJoin (σ₂.part ((Env.liberal M sem E F).part o)) σ₂.slots g₁ →
    s ∈ ρ.pool.dom → BStep M sem σ₂ s Bn N l₀ σ₂' →
    BigJoin (σ₂'.part ((Env.liberal M sem E F).part o)) σ₂'.slots g₁' →
    Disjoint σ₂.pool.dom σ₂.out.dom → Disjoint Bn g₁.2.2.2.dom →
    ∃ ρ' : Cfg 𝔸 S W Fml Y, Split σ₂' ρ' B ∧ BStep M sem ρ s Bn N l₀ ρ' ∧
      BigJoin (ρ'.part ((Env.liberal M sem (Env.roundEnv M sem E F) (roundF M sem E F)).part
        (LibSt.start S Y gB ((B, gB, o) : (Env.roundEnv M sem E F).Q)))) ρ'.slots g₁'

end

end SSA.V76b54c82.SC.Pool
