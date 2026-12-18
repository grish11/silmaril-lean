module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdThrRel.Thms
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdThrRelC

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdThrRelC
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt)
open _root_.SSA.V35c1ddb8.SC.Pool (BackTbl)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem ftr2_fml_sub {a z : Part 𝔸 W Fml} {n : 𝔸} {c : LCell Fml} {s : Bool} {R : Fml}
    (h : Sub a z) (ha : a.2.2.1.val n = some c) (hz : z.2.2.1.val n = some (LCell.full s R)) :
    c.fml = R :=
  proof_ftr2_fml_sub h ha hz

theorem ftr2_tbl_at {Q : Type u} [MulAction (FinPerm 𝔸) Q] {bd : FinPerm 𝔸}
    {σl : Cfg 𝔸 S W Fml Z} {x : LzSt 𝔸 S W Fml Y Q} {τ : Cfg 𝔸 S W Fml Y} {n : 𝔸} {φ : Fml}
    (h : BackTbl bd ∅ σl x τ) (hbdn : bd n = n) (hp : n ∉ x.priv)
    (hτ : τ.lk.val n = some (φ, .held)) :
    σl.lk.val n = some (φ, .held) ∧ (∀ e, x.pool.lk.val n = some e → e.2.isHeld = true) ∧
      (x.pool.lk.val n = none → n ∉ x.park.2.2.1.dom) :=
  proof_ftr2_tbl_at h hbdn hp hτ

theorem ftr2_fml_shown {Q : Type u} {σl : Cfg 𝔸 S W Fml Z} {x : LzSt 𝔸 S W Fml Y Q}
    {zl : Part 𝔸 W Fml} {n : 𝔸} {φ : Fml} {c : LCell Fml}
    (hFl : FitsAt sem σl (shown x) zl) (hσ : σl.lk.val n = some (φ, .held)) (hp : n ∉ x.priv)
    (hheld : ∀ e, x.pool.lk.val n = some e → e.2.isHeld = true)
    (hsub : Sub (cell W n c) x.prod) : c.fml = φ :=
  proof_ftr2_fml_shown hFl hσ hp hheld hsub

theorem ftrPrivTkOk (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FtrPrivTkOk M sem E own G Rs F τz d Jr :=
  proof_ftrPrivTkOk E own G Rs F τz d Jr

end

end SSA.V76b54c82.SC.Pool
