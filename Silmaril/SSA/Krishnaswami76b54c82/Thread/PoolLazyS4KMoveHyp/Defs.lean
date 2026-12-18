module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4K.Defs

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KMoveHyp
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Vcf4d4394.SC.Pool (OLRd)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

def OLRd.LblSide {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}
    {F : E.Q → Prop} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {τ : A → A'}
    {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop} (O : OLRd M sem E G F c τ Jr) :
    SSA.Pool.Lbl 𝔸 W Fml → Prop
  | .acquire n _ => OLRd.SideLk O n
  | .destroy n _ => OLRd.SideLk O n
  | .join a _ => OLRd.SideTh O a
  | _ => False

/-- Giving-name obligation for an entry read on the side of the first round. -/
def S4SideGiveOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (Jr : Y ⊕ A → Part 𝔸 W Fml → Prop)
    (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)) (J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml))
    (sd : Finset 𝔸) (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))
    (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) (τ : A → A') : Prop :=
  S4Hyp M sem E own G Rs F Jr J J' sd c c' τ →
  ∀ (t : 𝔸) (ot : Option Fml) (u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
    (Ls : List (RdL M sem E G F c τ Jr)) (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (gh : BkGh 𝔸)
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (D : Finset 𝔸) (σr σr' : Cfg 𝔸 S W Fml (Y ⊕ A))
    (q : (Env.goOn M sem E F (Tree.go c)).Q) (g' : Part 𝔸 W Fml)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q)
    (p : RdL M sem E G F c τ Jr) (lab : SSA.Pool.Lbl 𝔸 W Fml),
    FwdAt M sem E own G Rs F (Sum.map id τ) (Tree.go c) θ pre gh x (D, σr, q) l →
    S4At M sem E own G Rs F Jr J c c' τ sd t ot u Ls θ pre x (D, σr, q) l →
    p ∈ Ls.head? → Move sem σr q.2.1 (.node lab) σr' g' → Fits sem σr' g' →
    OLRd.LblSide p.2 lab →
    Disjoint (θ • (MvLbl.node lab : MvLbl 𝔸 W Fml (Y ⊕ A))).given x.env.free

/-- Giving-name obligation at continuation. -/
def S4ContGiveOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (Jr : Y ⊕ A → Part 𝔸 W Fml → Prop)
    (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)) (J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml))
    (sd : Finset 𝔸) (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))
    (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) (τ : A → A') : Prop :=
  S4Hyp M sem E own G Rs F Jr J J' sd c c' τ →
  ∀ (t : 𝔸) (ot : Option Fml) (u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
    (Ls : List (RdL M sem E G F c τ Jr)) (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (gh : BkGh 𝔸)
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (D : Finset 𝔸) (σr σr' : Cfg 𝔸 S W Fml (Y ⊕ A))
    (q q' : (Env.goOn M sem E F (Tree.go c)).Q)
    (B N : Finset 𝔸) (s : 𝔸) (zz : Y ⊕ A) (rp : Part 𝔸 W Fml) (o : Option Fml)
    (z : Part 𝔸 W Fml)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q) (acc : Bool)
    (lz : MvLbl 𝔸 W Fml (Y ⊕ A')),
    FwdAt M sem E own G Rs F (Sum.map id τ) (Tree.go c) θ pre gh x (D, σr, q) l →
    S4At M sem E own G Rs F Jr J c c' τ sd t ot u Ls θ pre x (D, σr, q) l →
    FitsAt sem σr q.2.1 z → (Env.goOn M sem E F (Tree.go c)).move q B N (.cont s zz rp o) acc q' →
    Move sem σr q.2.1 (.cont s zz rp o) σr' q'.2.1 → Fits sem σr' q'.2.1 →
    RsThr M sem (Env.liberal M sem E F) (Tree.go c) q B N (.cont s zz rp o) q' →
    LRel (fun (z : Y ⊕ A) (z' : Y ⊕ A') => z' = Sum.map id τ z)
      (θ • (MvLbl.cont s zz rp o : MvLbl 𝔸 W Fml (Y ⊕ A))) lz →
    Disjoint lz.given x.env.free

/-- Exclusion of a stop of the distinguished loop thread. -/
def S4LoopNoStopOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (Jr : Y ⊕ A → Part 𝔸 W Fml → Prop)
    (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)) (J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml))
    (sd : Finset 𝔸) (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))
    (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) (τ : A → A') : Prop :=
  S4Hyp M sem E own G Rs F Jr J J' sd c c' τ →
  ∀ (t : 𝔸) (ot : Option Fml) (u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
    (Ls : List (RdL M sem E G F c τ Jr)) (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (gh : BkGh 𝔸)
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (D : Finset 𝔸) (σr : Cfg 𝔸 S W Fml (Y ⊕ A)) (q : (Env.goOn M sem E F (Tree.go c)).Q)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q),
    FwdAt M sem E own G Rs F (Sum.map id τ) (Tree.go c) θ pre gh x (D, σr, q) l →
    S4At M sem E own G Rs F Jr J c c' τ sd t ot u Ls θ pre x (D, σr, q) l →
    ∀ (κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R Y)
      (p₀ : Part 𝔸 W Fml),
      q.1.pool.val t ≠ some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p₀)

end

end SSA.V76b54c82.SC.Pool
