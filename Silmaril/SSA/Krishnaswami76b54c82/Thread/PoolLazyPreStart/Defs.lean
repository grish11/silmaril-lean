module

public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBack.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyPreStart
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt.start tkn)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

/-- Entry condition before continuation. The `apart` field prevents collisions with old IDs. -/
structure PreStart (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml Z) (g : Part 𝔸 W Fml) (o : LibSt 𝔸 S W Fml Y E.Q)
    (sn : Finset 𝔸) : Prop where
  known : Known (Env.lazyOf M sem E G Rs F) D σ (Sum.inl (LzSt.start S Y g o sn))
  seen : sn ⊆ D ∧ G ⊆ sn ∧ Supports (↑sn : Set 𝔸) o ∧ Supports (↑sn : Set 𝔸) g
  libProd : BigJoin (o.pool.part (E.part o.env)) o.pool.slots o.prod
  conf : ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) σ ∧ Disjoint s o.free
  libConf : ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) o.pool ∧ Supports (↑s : Set 𝔸) o.env ∧
    Disjoint s o.free
  outThr : Disjoint σ.out.dom σ.pool.dom
  libThr : Disjoint o.pool.pool.dom σ.pool.dom
  libTok : Disjoint σ.tok.dom (o.pool.pool.dom ∪ o.pool.out.dom)
  libPrivThr : Disjoint o.priv σ.pool.dom
  libOld : o.pool.lk.dom ∪ o.pool.th.dom ⊆ o.priv ∧ Disjoint o.pool.pool.dom o.pool.out.dom
  tkFree : Disjoint (tkn g) o.free
  gFree : Disjoint G o.free
  oldTok : ∀ z : Part 𝔸 W Fml, FitsAt sem σ g z → Disjoint (tkn z) o.priv
  apart : Disjoint (σ.pool.dom ∪ σ.out.dom) (o.pool.pool.dom ∪ o.pool.out.dom ∪ o.priv)

end

end SSA.V76b54c82.SC.Pool
