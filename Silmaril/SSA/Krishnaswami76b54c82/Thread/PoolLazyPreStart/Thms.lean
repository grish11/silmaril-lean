module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyBackStart.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyPreStart.Defs
public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyPre.Thms
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolLazyPreStart

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyPreStart
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt tk)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt LzSt.start)
open _root_.SSA.Ve2a996fe.SC.Pool (BackStart Env.lazyOf LzThr)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

theorem PreStart.backStart {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    (H : BackHyp M sem E own G) {D : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml Z} {g z₀ : Part 𝔸 W Fml}
    {o : LibSt 𝔸 S W Fml Y E.Q} {sn B N : Finset 𝔸} {s : 𝔸} {z : Z} {r : Part 𝔸 W Fml}
    {tk : Option Fml} {x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    (hP : PreStart M sem E G Rs F D σ g o sn)
    (hF : FitsAt sem σ g z₀)
    (hm : LzThr M sem (Env.liberal M sem E F) G Rs (LzSt.start S Y g o sn) B N
      (.cont s z r tk) x₁)
    (hmv : Move sem σ g (.cont s z r tk) σ' (shown x₁))
    (hfit : Fits sem σ' (shown x₁))
    (hd : Disjoint B (D ∪ supp (𝔸 := 𝔸) z₀.1))
    (hK : Known (Env.lazyOf M sem E G Rs F) (D ∪ N ∪ supp (𝔸 := 𝔸) z₀.1) σ' (Sum.inl x₁)) :
    BackStart M sem E own G Rs F (D ∪ N ∪ supp (𝔸 := 𝔸) z₀.1) σ' x₁ :=
  PreStart.proof_backStart H hP hF hm hmv hfit hd hK

end

end SSA.V76b54c82.SC.Pool
