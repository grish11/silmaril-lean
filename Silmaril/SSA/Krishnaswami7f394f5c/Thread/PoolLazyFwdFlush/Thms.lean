module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdFlushA.Thms
import Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdFlush

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdFlush
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.V76b54c82.SC.Pool (FwdHyp)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem ffl_flush {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {Jr : Zr → Part 𝔸 W Fml → Prop}
    (H : FwdHyp M sem E own G Rs F τz d Jr) {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)}
    {gh : BkGh 𝔸} {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q} (n : ℕ) :
    ∀ (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) (Dl : Finset 𝔸) (σl : Cfg 𝔸 S W Fml Z),
      x.pool.lk.dom.card = n →
      FwdAtW M sem E own G Rs F τz d θ pre gh x r (Dl, σl, Sum.inl x) →
      ∃ (x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
        (l' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q),
        Relation.ReflTransGen
          (fun a b => (sys M sem (Env.lazyOf M sem E G Rs F)).move a false b ∧
            LzStepTo M sem E G Rs F (θ • r.2.1).toTbl x'.env.free x'.seen a b)
          (Dl, σl, Sum.inl x) l' ∧
        FwdAt M sem E own G Rs F τz d θ pre gh x' r l' ∧
        x'.priv = x.priv ∧ x'.env = x.env ∧ x.seen ⊆ x'.seen ∧ x'.pool.pool = x.pool.pool ∧
        (∀ m e, x'.pool.lk.val m = some e → x.pool.lk.val m = some e) ∧ x'.pool.th = x.pool.th :=
  proof_ffl_flush H n

theorem fwdFlushOk (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FwdFlushOk M sem E own G Rs F τz d Jr :=
  proof_fwdFlushOk E own G Rs F τz d Jr

end

end SSA.V7f394f5c.SC.Pool
