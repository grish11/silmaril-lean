module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdBindA.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdShareA.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdW.Thms
import Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdBindA

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdBindA
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt bdPerm)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.V76b54c82.SC.Pool (FwdHyp)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem fbd_one {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {Jr : Zr → Part 𝔸 W Fml → Prop}
    (H : FwdHyp M sem E own G Rs F τz d Jr) {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)}
    {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {Dl : Finset 𝔸} {σl : Cfg 𝔸 S W Fml Z} {w u : 𝔸}
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r (Dl, σl, Sum.inl x))
    (hb : (w, u) ∈ pre) (huD : u ∈ Dl) :
    w ∈ x.wait ∧ (∃ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) x ∧ u ∉ s₀) ∧
    (shown (x.bind w u)).2 = (shown x).2 ∧ (x.bind w u).priv = x.priv ∧
    (x.bind w u).wait ⊆ x.wait ∧
    bdPerm (pre.erase (w, u)) • (x.bind w u).pool = bdPerm pre • x.pool ∧
    bdPerm (pre.erase (w, u)) • (x.bind w u).park = bdPerm pre • x.park ∧
    FwdAtW M sem E own G Rs F τz d θ (pre.erase (w, u)) gh (x.bind w u) r
      (Dl, σl, Sum.inl (x.bind w u)) :=
  proof_fbd_one H hat hb huD

end

end SSA.V7f394f5c.SC.Pool
