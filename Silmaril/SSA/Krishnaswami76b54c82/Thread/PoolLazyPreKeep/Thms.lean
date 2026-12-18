module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyPreStart.Thms
public import Silmaril.SSA.KrishnaswamiUnifForward.Thread.PoolLazyPreKeep.Defs
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolLazyPreKeep

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyPreKeep
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt stripTok)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt.start)
open _root_.SSA.Vc314fd3e.SC.Pool (PreOut)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}

theorem PreStart.step_of_free (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent)
    {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {g : Part 𝔸 W Fml} {o : LibSt 𝔸 S W Fml Y E.Q}
    {sn : Finset 𝔸} {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hP : PreStart M sem E G Rs F D σ g o sn) (hgF : Disjoint (supp (𝔸 := 𝔸) g.1) o.free)
    (h : (sys M sem (Env.lazyOf M sem E G Rs F)).step (D, σ, Sum.inl (LzSt.start S Y g o sn)) v) :
    v.2.2 = Sum.inl (LzSt.start S Y g o sn) ∧ PreStart M sem E G Rs F v.1 v.2.1 g o sn :=
  PreStart.proof_step_of_free hW hI hP hgF h

theorem PreStart.move (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent) (hM : ∀ a, M.PersAct a)
    (hN : E.Named G)
    {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {g g' : Part 𝔸 W Fml} {o o' : LibSt 𝔸 S W Fml Y E.Q}
    {sn sn' : Finset 𝔸} {acc : Bool}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hP : PreStart M sem E G Rs F D σ g o sn)
    (h : (sys M sem (Env.lazyOf M sem E G Rs F)).move
      (D, σ, Sum.inl (LzSt.start S Y g o sn)) acc v)
    (hv : v.2.2 = Sum.inl (LzSt.start S Y g' o' sn')) :
    PreStart M sem E G Rs F v.1 v.2.1 g' o' sn' :=
  PreStart.proof_move hW hI hM hN hP h hv

theorem PreStart.move_part {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {g g' : Part 𝔸 W Fml}
    {o o' : LibSt 𝔸 S W Fml Y E.Q} {sn sn' : Finset 𝔸} {acc : Bool}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (h : (sys M sem (Env.lazyOf M sem E G Rs F)).move
      (D, σ, Sum.inl (LzSt.start S Y g o sn)) acc v)
    (hv : v.2.2 = Sum.inl (LzSt.start S Y g' o' sn')) :
    g' = stripTok o'.priv o'.prod :=
  PreStart.proof_move_part h hv

theorem PreStart.free_of_part (hN : E.Named G) {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z}
    {g : Part 𝔸 W Fml} {o : LibSt 𝔸 S W Fml Y E.Q} {sn : Finset 𝔸}
    (hP : PreStart M sem E G Rs F D σ g o sn) (hg : g = stripTok o.priv o.prod) :
    Disjoint (supp (𝔸 := 𝔸) g.1) o.free :=
  PreStart.proof_free_of_part hN hP hg

theorem PreOut.step
    {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {g : Part 𝔸 W Fml} {o : LibSt 𝔸 S W Fml Y E.Q}
    {sn : Finset 𝔸} {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hP : PreStart M sem E G Rs F D σ g o sn) (hO : PreOut σ o)
    (h : (sys M sem (Env.lazyOf M sem E G Rs F)).step (D, σ, Sum.inl (LzSt.start S Y g o sn)) v) :
    PreOut v.2.1 o :=
  PreOut.proof_step hP hO h

theorem PreOut.move
    {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {g g' : Part 𝔸 W Fml} {o o' : LibSt 𝔸 S W Fml Y E.Q}
    {sn sn' : Finset 𝔸} {acc : Bool}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hP : PreStart M sem E G Rs F D σ g o sn) (hO : PreOut σ o)
    (h : (sys M sem (Env.lazyOf M sem E G Rs F)).move
      (D, σ, Sum.inl (LzSt.start S Y g o sn)) acc v)
    (hv : v.2.2 = Sum.inl (LzSt.start S Y g' o' sn')) :
    PreOut v.2.1 o' :=
  PreOut.proof_move hP hO h hv

end

end SSA.V76b54c82.SC.Pool
