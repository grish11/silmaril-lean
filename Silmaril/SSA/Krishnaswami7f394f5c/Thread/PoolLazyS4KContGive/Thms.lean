module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4KRetB.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KMoveHyp.Thms
public import Silmaril.SSA.KrishnaswamiForwardStep.Thread.PoolLazyFwdStepSkel.Thms
import Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KContGive

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KContGive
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

theorem cg_given_cont {X : Type u} [Nominal 𝔸 X] (π : FinPerm 𝔸) (s : 𝔸) (y : X)
    (r : Part 𝔸 W Fml) (o : Option Fml) (k : 𝔸) :
    k ∈ (MvLbl.cont (π s) (π • y) (π • r) (π • o) : MvLbl 𝔸 W Fml X).given ↔
      π⁻¹ k ∈ (MvLbl.cont s y r o : MvLbl 𝔸 W Fml X).given :=
  proof_cg_given_cont π s y r o k

theorem cg_out_cont {X : Type u} (σ : Cfg 𝔸 S W Fml X) (a : 𝔸) :
    ((σ.dropOut a).dropTok a).out.dom ⊆ σ.out.dom :=
  proof_cg_out_cont σ a

theorem s4ContGiveOk {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
    {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
    {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'} :
    S4ContGiveOk M sem E own G Rs F Jr J J' sd c c' τ :=
  proof_s4ContGiveOk

end

end SSA.V7f394f5c.SC.Pool
