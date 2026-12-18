module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwd.Defs

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdThrJoinA
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt bdPerm)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.V76b54c82.SC.Pool (FwdHyp)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)
open _root_.SSA.Ve4af7af9.SC.Pool (TakesOut)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

def FtjAt (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop)
    (C : FinPerm 𝔸 → List (𝔸 × 𝔸) → LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q) → 𝔸 →
      Part 𝔸 W Fml → Prop) : Prop :=
  FwdHyp M sem E own G Rs F τz d Jr →
  ∀ (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (gh : BkGh 𝔸)
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (D : Finset 𝔸) (σr σr' : Cfg 𝔸 S W Fml Zr) (q q' : (Env.goOn M sem E F d).Q)
    (B N : Finset 𝔸) (a : 𝔸) (pq : Part 𝔸 W Fml) (z : Part 𝔸 W Fml)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) (acc : Bool),
    C θ pre x a pq →
    FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, q) l →
    FitsAt sem σr q.2.1 z → BsThr M sem (Env.liberal M sem E F) q B N (.node (.join a pq)) q' →
    (acc = true → F q.2.2.env) →
    Move sem σr q.2.1 (.node (.join a pq)) σr' q'.2.1 → Fits sem σr' q'.2.1 →
    Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1) →
    (∀ lz : MvLbl 𝔸 W Fml Z, TakesOut pre x (θ • (.node (.join a pq) : MvLbl 𝔸 W Fml Zr)) →
        LRel (fun (z : Zr) (z' : Z) => z' = τz z) (θ • (.node (.join a pq) : MvLbl 𝔸 W Fml Zr)) lz →
      Disjoint lz.given x.env.free) →
    (∀ (a' : 𝔸) (p' : Part 𝔸 W Fml),
      (.node (.join a pq) : MvLbl 𝔸 W Fml Zr) = .node (.stop a' p') → θ a' ∈ x.priv) →
    (∀ (s : 𝔸) (z : Zr) (p : Part 𝔸 W Fml), σr.out.val s = some (z, p) → Jr z p) →
    q'.1.out = FMap.empty → (q.1.pool ≠ FMap.empty → q'.1.pool ≠ FMap.empty) →
    (q'.1.pool ≠ FMap.empty → σr'.out = FMap.empty) →
    FwdMoveTo M sem E own G Rs F τz d θ pre x (q.1.pool = FMap.empty) D q B N
      (.node (.join a pq)) acc False
      (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') l

def FtjPrivOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) : Prop :=
  FtjAt M sem E own G Rs F τz d Jr fun θ pre x a _ =>
    x.pool.th.val ((bdPerm pre)⁻¹ (θ a)) ≠ none ∧ (bdPerm pre)⁻¹ (θ a) ∈ x.priv

def FtjCopyOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) : Prop :=
  FtjAt M sem E own G Rs F τz d Jr fun θ pre x a _ =>
    x.pool.th.val ((bdPerm pre)⁻¹ (θ a)) ≠ none ∧ (bdPerm pre)⁻¹ (θ a) ∉ x.priv

def FtjOutOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) : Prop :=
  FtjAt M sem E own G Rs F τz d Jr fun θ pre x a pq =>
    x.pool.th.val ((bdPerm pre)⁻¹ (θ a)) = none ∧ ∀ b ∈ pre, b.2 ∉ supp (𝔸 := 𝔸) (θ • pq)

def FtjBindOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) : Prop :=
  FtjAt M sem E own G Rs F τz d Jr fun θ pre x a pq =>
    x.pool.th.val ((bdPerm pre)⁻¹ (θ a)) = none ∧ ∃ b ∈ pre, b.2 ∈ supp (𝔸 := 𝔸) (θ • pq)

end

end SSA.V7f394f5c.SC.Pool
