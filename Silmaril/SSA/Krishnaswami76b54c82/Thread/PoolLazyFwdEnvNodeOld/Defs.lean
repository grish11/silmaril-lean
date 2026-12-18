module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwd.Defs

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdEnvNodeOld
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LbThr LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt bdPerm)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.rest)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

def FonCopyKeptL {Q : Type u} [MulAction (FinPerm 𝔸) Q] (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸))
    (x : LzSt 𝔸 S W Fml Y Q) (σr σr' : Cfg 𝔸 S W Fml Zr) : Prop :=
  ∀ (ℓ : 𝔸) (R : Fml) (p : Part 𝔸 W Fml), (bdPerm pre • x.pool).lk.val ℓ = some (R, .free p) →
    ℓ ∉ x.priv → (θ • σr').lk.val ℓ = (θ • σr).lk.val ℓ

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]

def FonNBAt (P : SSA.Pool.Lbl 𝔸 W Fml → Prop) (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸)
    (G : Finset 𝔸) (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) : Prop :=
  FwdHyp M sem E own G Rs F τz d Jr →
  ∀ (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (gh : BkGh 𝔸)
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (D : Finset 𝔸) (σr σr' : Cfg 𝔸 S W Fml Zr) (q q' : (Env.goOn M sem E F d).Q)
    (B N : Finset 𝔸) (lab : SSA.Pool.Lbl 𝔸 W Fml) (z : Part 𝔸 W Fml)
    (Dl : Finset 𝔸) (σl : Cfg 𝔸 S W Fml Z) (acc : Bool),
    P lab →
    FwdAtW M sem E own G Rs F τz d θ pre gh x (D, σr, q) (Dl, σl, Sum.inl x) →
    FitsAt sem σr q.2.1 z →
    BsEnv sem (Env.liberal M sem E F) q B N (.node lab) acc q' → q'.1 = q.1 →
    LbThr M sem E q.2.2 B N (.node lab) q'.2.2 → (acc = true → F q.2.2.env) →
    Move sem σr q.2.1 (.node lab) σr' q'.2.1 → Fits sem σr' q'.2.1 →
    Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1) →
    FonCopyKeptL θ pre x σr σr' →
    Disjoint (θ • (MvLbl.node lab : MvLbl 𝔸 W Fml Zr)).given x.env.free →
    q.1.pool ≠ FMap.empty → q'.2.2.free = q.2.2.free →
    ((θ • (MvLbl.node lab : MvLbl 𝔸 W Fml Z)).given ⊆ Dl ∧
      Disjoint (θ • (MvLbl.node lab : MvLbl 𝔸 W Fml Z)).names x.wait) ∧
    ((∀ b ∈ pre, b.2 ∉ (θ • (MvLbl.node lab : MvLbl 𝔸 W Fml Z)).given) →
      ∃ (x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) (σl' : Cfg 𝔸 S W Fml Z)
        (zl : Part 𝔸 W Fml),
        FitsAt sem σl (shown x) zl ∧
        (Env.rest M sem (Env.liberal M sem E F) G (fun q : LibSt 𝔸 S W Fml Y E.Q => q.free) Rs
          fun x => F x.env).move x ∅ (N.map θ.toEmbedding)
          (θ • (MvLbl.node lab : MvLbl 𝔸 W Fml Z)) acc x₁ ∧
        Move sem σl (shown x) (θ • (MvLbl.node lab : MvLbl 𝔸 W Fml Z)) σl' (shown x₁) ∧
        Fits sem σl' (shown x₁) ∧
        FwdAtW M sem E own G Rs F τz d θ pre gh x₁ (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q')
          (Dl ∪ N.map θ.toEmbedding ∪ supp (𝔸 := 𝔸) zl.1, σl', Sum.inl x₁))

end

end SSA.V76b54c82.SC.Pool
