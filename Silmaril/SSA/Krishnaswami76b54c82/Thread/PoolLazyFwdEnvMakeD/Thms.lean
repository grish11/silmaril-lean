module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvMakeC.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvQuiet.Thms
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvMakeD

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdEnvMakeD
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LbThr LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem fmk_quiet_of_make {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
    {o o' : LibSt 𝔸 S W Fml Y E.Q} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Y}
    (h : LbThr M sem E o B N l o') (hfr : o'.free ≠ o.free) : l = .quiet :=
  proof_fmk_quiet_of_make h hfr

theorem fmk_thr_slot {X : Type u} [Nominal 𝔸 X] {σ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} (h : σ.pool.val s = some (c, p)) :
    Slot.thr s ∈ σ.slots ∧ σ.part g (.thr s) = p :=
  proof_fmk_thr_slot h

theorem fmk_lk_slot {X : Type u} [Nominal 𝔸 X] {σ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {ℓ : 𝔸}
    {R : Fml} {e : LockE (Part 𝔸 W Fml)} (h : σ.lk.val ℓ = some (R, e)) :
    Slot.lock ℓ ∈ σ.slots ∧ σ.part g (.lock ℓ) = e.part :=
  proof_fmk_lk_slot h

theorem fmk_th_slot {X : Type u} [Nominal 𝔸 X] {σ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {a : 𝔸}
    {Q : Fml} {e : ThrE (Part 𝔸 W Fml)} (h : σ.th.val a = some (Q, e)) :
    Slot.ent a ∈ σ.slots ∧ σ.part g (.ent a) = e.part :=
  proof_fmk_th_slot h

theorem fmk_after (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    {start : Prop}
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop)
    (H : FwdHyp M sem E own G Rs F τz d Jr) (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸))
    (gh : BkGh 𝔸) (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (D : Finset 𝔸) (σr σr' : Cfg 𝔸 S W Fml Zr) (q q' : (Env.goOn M sem E F d).Q)
    (B N : Finset 𝔸) (lb : MvLbl 𝔸 W Fml Zr) (z : Part 𝔸 W Fml)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) (acc : Bool)
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x (D, σr, q) l)
    (hfit : FitsAt sem σr q.2.1 z) (hl : LRel NoRes lb (.quiet : MvLbl 𝔸 W Fml Y))
    (hm : BsEnv sem (Env.liberal M sem E F) q B N .quiet acc q')
    (hlb : LbThr M sem E q.2.2 B N .quiet q'.2.2)
    (hacc : acc = true → F q.2.2.env)
    (hMv : Move sem σr q.2.1 lb σr' q'.2.1) (hF : Fits sem σr' q'.2.1)
    (hB : Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1)) (hne : q.1.pool ≠ FMap.empty) :
    FwdMoveToW M sem E own G Rs F τz d θ pre start D acc (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') l :=
  proof_fmk_after E own G Rs F τz d Jr H θ pre gh x D σr σr' q q' B N lb z l acc hat hfit hl hm hlb hacc hMv hF
    hB hne

end

end SSA.V76b54c82.SC.Pool
