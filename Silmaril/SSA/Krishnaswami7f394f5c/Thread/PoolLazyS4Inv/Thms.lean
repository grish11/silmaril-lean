module

public import Silmaril.SSA.Krishnaswami.Model.HeapMachine.Defs
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdStart.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4Inv.Defs
import Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4Inv

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4Inv
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem fwdRunOk_of {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
    {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
    {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}
    (hK : S4KeepOk M sem E own G Rs F Jr J J' sd c c' τ) :
    FwdRunOk M sem E own G Rs F Jr J J' sd c c' τ :=
  proof_fwdRunOk_of hK

end

end SSA.V7f394f5c.SC.Pool
