module

public import Silmaril.SSA.Krishnaswami.EEC.Sem.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyBackShared.Thms
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolLazyBackMid

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyBackMid
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt)
open _root_.SSA.V292a0645.SC.Pool (HeapOk)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzBd LzSt)
open _root_.SSA.V35c1ddb8.SC.Pool (PrAt)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.Ve2a996fe.SC.Pool (BackInv)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)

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

theorem heapOk_inl (H : BackHyp M sem E own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    (hI : BackInv sem own G gh D σ x ((Env.liberal M sem E F).part x.env) (E.part x.env.env))
    (hpr : PrAt bs x) : HeapOk bs (shown x) x :=
  proof_heapOk_inl H hI hpr

theorem heapOk_mid (H : BackHyp M sem E own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ σ₁ : Cfg 𝔸 S W Fml Z} {z g' : Part 𝔸 W Fml} {x y₀ x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z} {acc : Bool}
    (hI : BackInv sem own G gh D σ x ((Env.liberal M sem E F).part x.env) (E.part x.env.env))
    (hDσ : Supports (↑D : Set 𝔸) σ) (hDx : Supports (↑D : Set 𝔸) x)
    (hfit : FitsAt sem σ (shown x) z) (hbd : LzBd x l y₀)
    (hmv : (SSA.Ve2a996fe.SC.Pool.Env.rest M sem (Env.liberal M sem E F) G (fun q : LibSt 𝔸 S W Fml Y E.Q => q.free)
      Rs fun x => F x.env).move y₀ B N l acc x₁)
    (hok : MvOk sem (shown x) l g') (hmove : Move sem σ (shown x) l σ₁ g') (hfit₁ : Fits sem σ₁ g')
    (hd : Disjoint B (D ∪ supp z.1)) (hout : σ.out = FMap.empty) (hout₁ : σ₁.out = FMap.empty)
    (hpr : PrAt bs x₁)
    (hI₁ : BackInv sem own G gh (D ∪ N ∪ supp z.1) σ₁ x₁ ((Env.liberal M sem E F).part x₁.env)
      (E.part x₁.env.env))
    (hsh : g'.2 = (shown x₁).2) :
    HeapOk bs g' x₁ :=
  proof_heapOk_mid H hI hDσ hDx hfit hbd hmv hok hmove hfit₁ hd hout hout₁ hpr hI₁ hsh

end

end SSA.V76b54c82.SC.Pool
