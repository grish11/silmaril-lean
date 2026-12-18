module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvNodeOld.Defs

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdEnvNodeOldA
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LbThr LibSt stripTok)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt bdPerm tkn)
open _root_.SSA.V35c1ddb8.SC.Pool (BackTbl)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

structure FonNodeTok {Q : Type u} (sem : Fml → Set (Part 𝔸 W Fml)) (x : LzSt 𝔸 S W Fml Y Q)
    (free : Finset 𝔸) (p' : Part 𝔸 W Fml) (σl' : Cfg 𝔸 S W Fml Z) (gL' : Part 𝔸 W Fml)
    (lbl : MvLbl 𝔸 W Fml Z) : Prop where
  tkFree : Disjoint (tkn p') free
  slotFree : ∀ i ∈ σl'.slots, Disjoint (tkn (σl'.part (shown ({ x with prod := p' })) i)) free
  slotPriv : ∀ i ∈ σl'.slots, Disjoint (tkn (σl'.part (shown ({ x with prod := p' })) i)) x.priv
  privLk : ∀ (n : 𝔸) (φ : Fml) (e : LockE (Part 𝔸 W Fml)), σl'.lk.val n = some (φ, e) →
    ∀ r ∈ sem φ, Disjoint (tkn r) x.priv
  privTh : ∀ (n : 𝔸) (φ : Fml) (e : ThrE (Part 𝔸 W Fml)), σl'.th.val n = some (φ, e) →
    (∀ r ∈ sem φ, Disjoint (tkn r) x.priv) ∨ (e = .running ∧ n ∉ x.pool.pool.dom)
  cpHeld : ∀ (ℓ : 𝔸) (R : Fml), x.pool.lk.val ℓ = some (R, .held) → ℓ ∉ x.priv →
    ∀ (R' : Fml) (e : LockE (Part 𝔸 W Fml)), σl'.lk.val ℓ = some (R', e) → R' = R
  privTk : Disjoint (tkn gL') x.priv
  keyTbl : Disjoint (σl'.lk.dom ∪ σl'.th.dom) free
  stop : ∀ (a : 𝔸) (p : Part 𝔸 W Fml), lbl = .node (.stop a p) → stripTok x.priv p = p

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]

def FonLblOk (P : SSA.Pool.Lbl 𝔸 W Fml → Prop) (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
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
      ∃ (p' : Part 𝔸 W Fml) (Tl' : Tbl 𝔸 W Fml),
        BigJoin (x.pool.part ((Env.liberal M sem E F).part (θ • q'.2.2))) x.pool.slots p' ∧
        Move sem σl (shown x) (θ • (MvLbl.node lab : MvLbl 𝔸 W Fml Z)) (σl.withTbl Tl')
          (shown ({ x with prod := p' })) ∧
        Fits sem (σl.withTbl Tl') (shown ({ x with prod := p' })) ∧
        BackTbl (bdPerm pre) ∅ (σl.withTbl Tl') x ((θ • q'.1).withTbl (θ • σr').toTbl) ∧
        FonNodeTok sem x x.env.free p' (σl.withTbl Tl') ((Env.liberal M sem E F).part (θ • q'.2.2))
          (θ • (MvLbl.node lab : MvLbl 𝔸 W Fml Z)))

end

end SSA.V76b54c82.SC.Pool
