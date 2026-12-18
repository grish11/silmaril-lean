module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KI2Kn.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KFirst.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KFirstDk.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KCopy.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KSideTok.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KPre.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KCutK.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KPriv.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KBegs.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KCarryA.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KCarryC.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KCarryCore.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KCarryK.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KCarryKS.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KCarryL.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KCarryN.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KCut.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KI2Alpha.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KI3Begin.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KI3Dark.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KI5.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KI6.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KLinkMv.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KMoveFrLag.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KMoveFrThr.Thms
import Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KClose

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KClose
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem s4StepFrOk : S4StepFrOk M sem E own G Rs F Jr J J' sd c c' τ :=
  proof_s4StepFrOk

theorem s4CarryCore : S4CarryCoreOk M sem E own G Rs F Jr J J' sd c c' τ :=
  proof_s4CarryCore

theorem s4CarryOk' : S4CarryOk' M sem E own G Rs F Jr J J' sd c c' τ :=
  proof_s4CarryOk'

theorem s4CarryKOk' : S4CarryKOk' M sem E own G Rs F Jr J J' sd c c' τ :=
  proof_s4CarryKOk'

theorem s4DkI5 : S4DkI5Ok M sem E own G Rs F Jr J J' sd c c' τ :=
  proof_s4DkI5

theorem s4DkI6 : S4DkI6Ok M sem E own G Rs F Jr J J' sd c c' τ :=
  proof_s4DkI6

theorem s4BegsFr : S4BegsFrOk M sem E own G Rs F Jr J J' sd c c' τ :=
  proof_s4BegsFr

theorem s4DkI4 : S4DkI4Ok M sem E own G Rs F Jr J J' sd c c' τ :=
  proof_s4DkI4

theorem s4DkI3 : S4DkI3Ok M sem E own G Rs F Jr J J' sd c c' τ :=
  proof_s4DkI3

theorem s4DkI2Ok' (hA : I2AlphaOk sem M own G c τ)
    (hB : I2BeginOk sem M E own G Rs F Jr J J' sd c c' τ) :
    S4DkI2Ok M sem E own G Rs F Jr J J' sd c c' τ :=
  proof_s4DkI2Ok' hA hB

theorem s4MoveFr : S4MoveFrOk M sem E own G Rs F Jr J J' sd c c' τ :=
  proof_s4MoveFr

theorem s4DkI2Ok'' (hB : I2BeginOk sem M E own G Rs F Jr J J' sd c c' τ) :
    S4DkI2Ok M sem E own G Rs F Jr J J' sd c c' τ :=
  proof_s4DkI2Ok'' hB

theorem s4DkI2 : S4DkI2Ok M sem E own G Rs F Jr J J' sd c c' τ :=
  proof_s4DkI2

/-- All sixteen leaves hold for the revised stage relation.
The resulting preservation theorem retains the guards of `S4KeepOk`. -/
theorem s4KeepOk : S4KeepOk M sem E own G Rs F Jr J J' sd c c' τ :=
  proof_s4KeepOk

end

end SSA.V7f394f5c.SC.Pool
