module

public import Silmaril.SSA.KrishnaswamiStageInvariant.Thread.PoolLazyS4Inv.Defs

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KOpqB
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
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y A : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]

def OpqEarlyOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (F : E.Q → Prop) : Prop :=
  ∀ (σ₂ ρ B σ₂' : Cfg 𝔸 S W Fml Y) (gB g₁ g₁' : Part 𝔸 W Fml) (o : LibSt 𝔸 S W Fml Y E.Q)
    (s : 𝔸) (Bn N : Finset 𝔸) (l₀ : MvLbl 𝔸 W Fml Y) (acc : Bool),
    Split σ₂ ρ B → BigJoin (B.part ((Env.liberal M sem E F).part o)) B.slots gB →
    BigJoin (σ₂.part ((Env.liberal M sem E F).part o)) σ₂.slots g₁ →
    s ∈ B.pool.dom → BStep M sem σ₂ s Bn N l₀ σ₂' →
    BigJoin (σ₂'.part ((Env.liberal M sem E F).part o)) σ₂'.slots g₁' →
    Disjoint σ₂.pool.dom σ₂.out.dom → Disjoint Bn g₁.2.2.2.dom →
    (acc = true → F o.env) →
    ∃ (B' : Cfg 𝔸 S W Fml Y) (gB' : Part 𝔸 W Fml), Split σ₂' ρ B' ∧
      BigJoin (B'.part ((Env.liberal M sem E F).part o)) B'.slots gB' ∧
      BsEnv sem (Env.liberal M sem (Env.roundEnv M sem E F) (roundF M sem E F))
        (ρ, g₁, LibSt.start S Y gB ((B, gB, o) : (Env.roundEnv M sem E F).Q)) Bn Bn l₀ acc
        (ρ, g₁', LibSt.start S Y gB' ((B', gB', o) : (Env.roundEnv M sem E F).Q))

def OpqEnvOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (F : E.Q → Prop) : Prop :=
  ∀ (σ₂ ρ B σ₂' : Cfg 𝔸 S W Fml Y) (gB g₁ g₁' : Part 𝔸 W Fml) (o o' : LibSt 𝔸 S W Fml Y E.Q)
    (Bn N : Finset 𝔸) (l₀ : MvLbl 𝔸 W Fml Y) (acc : Bool),
    Split σ₂ ρ B → BigJoin (B.part ((Env.liberal M sem E F).part o)) B.slots gB →
    BigJoin (σ₂.part ((Env.liberal M sem E F).part o)) σ₂.slots g₁ →
    BsEnv sem (Env.liberal M sem E F) (σ₂, g₁, o) Bn N l₀ acc (σ₂', g₁', o') →
    ∃ (ρ' B' : Cfg 𝔸 S W Fml Y) (gB' : Part 𝔸 W Fml), Split σ₂' ρ' B' ∧
      BigJoin (B'.part ((Env.liberal M sem E F).part o')) B'.slots gB' ∧
      BsEnv sem (Env.liberal M sem (Env.roundEnv M sem E F) (roundF M sem E F))
        (ρ, g₁, LibSt.start S Y gB ((B, gB, o) : (Env.roundEnv M sem E F).Q)) Bn Bn l₀ acc
        (ρ', g₁', LibSt.start S Y gB' ((B', gB', o') : (Env.roundEnv M sem E F).Q))

end

end SSA.V76b54c82.SC.Pool
