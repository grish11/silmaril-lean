module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvNodeOldC.Defs
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdBind.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdEnvNodeOldB.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdEnvNodeOldC.Defs
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdFlush.Thms
import Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdEnvNodeOldC

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdEnvNodeOldC
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.V76b54c82.SC.Pool (fonIsDetach fonIsMade)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
  {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {Jr : Zr → Part 𝔸 W Fml → Prop}

theorem fonLblOk_or {P₁ P₂ : SSA.Pool.Lbl 𝔸 W Fml → Prop}
    (h₁ : FonLblOk P₁ M sem E own G Rs F τz d Jr) (h₂ : FonLblOk P₂ M sem E own G Rs F τz d Jr) :
    FonLblOk (fun l => P₁ l ∨ P₂ l) M sem E own G Rs F τz d Jr :=
  proof_fonLblOk_or h₁ h₂

theorem fonLblOk_made : FonLblOk fonIsMade M sem E own G Rs F τz d Jr :=
  proof_fonLblOk_made

theorem feoAfterNodeDetach (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FeoAfterAt (fun l₀ => ∃ lab, l₀ = .node lab ∧ fonIsDetach lab) M sem E own G Rs F τz d Jr :=
  proof_feoAfterNodeDetach E own G Rs F τz d Jr

theorem feoAfterNodeOk_of (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop)
    (hT : FonTakeOk M sem E own G Rs F τz d Jr) (hG : FonGiveOk M sem E own G Rs F τz d Jr) :
    FeoAfterAt (fun l₀ => ∃ lab, l₀ = .node lab) M sem E own G Rs F τz d Jr :=
  proof_feoAfterNodeOk_of E own G Rs F τz d Jr hT hG

end

end SSA.V7f394f5c.SC.Pool
