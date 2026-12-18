module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyPreStart.Defs
public import Silmaril.SSA.KrishnaswamiUnifForward.Thread.PoolLazyFwd.Defs

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdStepSkel
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt LzSt.start)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.Vc314fd3e.SC.Pool (LibSt.noFree LzSt.noFree)
open _root_.SSA.Ve2a996fe.SC.Pool (BackInv)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

def FwdPhase (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (ρ : Cfg 𝔸 S W Fml Y) (σro : FMap 𝔸 (Zr × Part 𝔸 W Fml)) (gh : BkGh 𝔸)
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) (Dl : Finset 𝔸) (σl : Cfg 𝔸 S W Fml Z) :
    Prop :=
  (ρ.pool = FMap.empty ∧
      ∃ (g : Part 𝔸 W Fml) (sn : Finset 𝔸), x = LzSt.start S Y g x.env sn ∧
        g = (Env.liberal M sem E F).part x.env ∧
        PreStart M sem E G Rs F Dl σl g (LibSt.noFree x.env) sn) ∨
    (ρ.pool ≠ FMap.empty ∧ σro = FMap.empty ∧
      BackInv (Q := E.Q) sem own G gh Dl σl (LzSt.noFree x)
        ((Env.liberal M sem E F).part x.env) (E.part x.env.env))

end

end SSA.V76b54c82.SC.Pool
