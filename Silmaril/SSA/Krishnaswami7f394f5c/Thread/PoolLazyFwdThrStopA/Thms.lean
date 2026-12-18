module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdThrBase.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdThrFork.Thms
public import Silmaril.SSA.KrishnaswamiForwardThreads.Thread.PoolLazyFwdThrStopA.Thms
import Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdThrStopA

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdThrStopA
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt bdPerm)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.V76b54c82.SC.Pool (FwdHyp)
open _root_.SSA.Vc314fd3e.SC.Pool (LzSt.noFree)
open _root_.SSA.Ve2a996fe.SC.Pool (BackInv)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y}

theorem fts_ctx {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {D : Finset 𝔸} {σr : Cfg 𝔸 S W Fml Zr}
    {ρ : Cfg 𝔸 S W Fml Y} {ga : Part 𝔸 W Fml} {o : LibSt 𝔸 S W Fml Y E.Q}
    {Dl : Finset 𝔸} {σl : Cfg 𝔸 S W Fml Z}
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x (D, σr, (ρ, ga, o)) (Dl, σl, Sum.inl x))
    {s : 𝔸} {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R Y}
    {p : Part 𝔸 W Fml} {Q : Fml}
    (ht : ρ.pool.val s = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p))
    (htok : ρ.tok.val s = some Q) :
    ρ.pool ≠ FMap.empty ∧ σr.out = FMap.empty ∧
    BackInv (Q := E.Q) sem own G gh Dl σl (LzSt.noFree x) ((Env.liberal M sem E F).part x.env)
      (E.part x.env.env) ∧
    bdPerm pre (θ s) = θ s ∧ ((bdPerm pre)⁻¹ * θ) s = θ s ∧
    x.pool.pool = ((bdPerm pre)⁻¹ * θ) • ρ.pool ∧ x.pool.tok = ((bdPerm pre)⁻¹ * θ) • ρ.tok ∧
    x.pool.pool.val (θ s) = some (Tree.node ⟨.inr .stop, PUnit.unit⟩
      (fun r => ((bdPerm pre)⁻¹ * θ) • κ (((bdPerm pre)⁻¹ * θ)⁻¹ • r)),
      ((bdPerm pre)⁻¹ * θ) • p) ∧
    x.pool.tok.val (θ s) = some (((bdPerm pre)⁻¹ * θ) • Q) :=
  proof_fts_ctx hat ht htok

theorem fts_priv {Jr : Zr → Part 𝔸 W Fml → Prop}
    {start : Prop}
    (H : FwdHyp M sem E own G Rs F τz d Jr)
    {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {D : Finset 𝔸} {σr σr' : Cfg 𝔸 S W Fml Zr}
    {ρ ρ' : Cfg 𝔸 S W Fml Y} {ga ga' : Part 𝔸 W Fml} {o : LibSt 𝔸 S W Fml Y E.Q}
    {z : Part 𝔸 W Fml} {acc : Bool} {Dl : Finset 𝔸} {σl : Cfg 𝔸 S W Fml Z}
    {s : 𝔸} {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R Y}
    {p : Part 𝔸 W Fml} {Q : Fml}
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, (ρ, ga, o)) (Dl, σl, Sum.inl x))
    (hfit : FitsAt sem σr ga z)
    (hb : BsThr M sem (Env.liberal M sem E F) (ρ, ga, o) ∅ ∅ (.node (.stop s p)) (ρ', ga', o))
    (hacc : acc = true → F o.env)
    (hMv : Move sem σr ga (.node (.stop s p)) σr' ga') (hF : Fits sem σr' ga')
    (ho : ρ'.out = FMap.empty) (hkp : ρ'.pool ≠ FMap.empty) (ho' : σr'.out = FMap.empty)
    (ht : ρ.pool.val s = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p))
    (htok : ρ.tok.val s = some Q) (hpQ : p ∈ sem Q)
    (hpriv : θ s ∈ x.priv) :
    FwdMoveTo M sem E own G Rs F τz d θ pre x start D (ρ, ga, o) ∅ ∅ (.node (.stop s p)) acc False
      (D ∪ ∅ ∪ supp (𝔸 := 𝔸) z.1, σr', (ρ', ga', o)) (Dl, σl, Sum.inl x) :=
  proof_fts_priv H hat hfit hb hacc hMv hF ho hkp ho' ht htok hpQ hpriv

end

end SSA.V7f394f5c.SC.Pool
