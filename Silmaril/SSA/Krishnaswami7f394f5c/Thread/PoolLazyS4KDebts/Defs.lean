module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4K.Defs

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KDebts
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt Rd Rounds)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt SafeActs)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.V76b54c82.SC.Pool (OLStartAt RdL)
open _root_.SSA.V79f482db.SC.Pool (CopyKept Env.roundEnv)
open _root_.SSA.V96c4f21a.SC.Pool (NotGiven)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Vcf4d4394.SC.Pool (OLRd OpaqueRd roundF)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

def CopyEnvOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) : Prop :=
  ∀ (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (gh : BkGh 𝔸)
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (D : Finset 𝔸) (σr σr' : Cfg 𝔸 S W Fml Zr) (q q' : (Env.goOn M sem E F d).Q)
    (B N : Finset 𝔸) (lb : MvLbl 𝔸 W Fml Zr) (l₀ : MvLbl 𝔸 W Fml Y) (acc : Bool)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q),
    FwdAtW M sem E own G Rs F τz d θ pre gh x (D, σr, q) l →
    NoExp sem l.2.1 ((Env.liberal M sem E F).part x.env) pre x →
    Move sem σr q.2.1 lb σr' q'.2.1 → Fits sem σr' q'.2.1 → LRel NoRes lb l₀ →
    BsEnv sem (Env.liberal M sem E F) q B N l₀ acc q' → CopyKept θ pre x σr σr'

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable (M) (sem) (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸)
  (G : Finset 𝔸) (Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop)
  (F : E.Q → Prop) (Jr : Y ⊕ A → Part 𝔸 W Fml → Prop)
  (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)) (J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml))
  (sd : Finset 𝔸) (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))
  (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) (τ : A → A')

def OLKeepStOk : Prop :=
  ∀ (s : 𝔸) (O O' : OLRd M sem E G F c τ Jr), OLSt own s O O' →
    (∀ n, (∃ e, O.r.2.1.lk.val n = some e) → (SSA.V76b54c82.SC.Pool.OLRd.SideLk O) n → (SSA.V76b54c82.SC.Pool.OLRd.SideLk O') n) ∧
    ∀ a, (∃ e, O.r.2.1.th.val a = some e) → (SSA.V76b54c82.SC.Pool.OLRd.SideTh O) a → (SSA.V76b54c82.SC.Pool.OLRd.SideTh O') a

def OLKeepMvOk : Prop :=
  ∀ (K : Cfg 𝔸 S W Fml (Y ⊕ A) → Cfg 𝔸 S W Fml (Y ⊕ A) →
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q →
      Finset 𝔸 → Finset 𝔸 → MvLbl 𝔸 W Fml (Y ⊕ A) → Bool →
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q → Prop)
    (O O' : OLRd M sem E G F c τ Jr), OLMv own K O O' →
    (∀ n e, O.r.2.1.lk.val n = some e → O'.r.2.1.lk.val n = some e → (SSA.V76b54c82.SC.Pool.OLRd.SideLk O) n →
      (SSA.V76b54c82.SC.Pool.OLRd.SideLk O') n ∧ O'.θ n = O.θ n ∧ O'.θ • e = O.θ • e) ∧
    ∀ n e, O.r.2.1.th.val n = some e → O'.r.2.1.th.val n = some e → (SSA.V76b54c82.SC.Pool.OLRd.SideTh O) n →
      (SSA.V76b54c82.SC.Pool.OLRd.SideTh O') n ∧ O'.θ n = O.θ n ∧ O'.θ • e = O.θ • e

def OLNotGivenMvOk : Prop :=
  ∀ (K : Cfg 𝔸 S W Fml (Y ⊕ A) → Cfg 𝔸 S W Fml (Y ⊕ A) →
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q →
      Finset 𝔸 → Finset 𝔸 → MvLbl 𝔸 W Fml (Y ⊕ A) → Bool →
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q → Prop)
    (t : 𝔸) (e e' : Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q))
    (O O' : OLRd M sem E G F c τ Jr), OLMv own K O O' → e'.1 = e.1 →
    ∀ n, NotGiven M sem G F c c' τ Jr t e O n → NotGiven M sem G F c c' τ Jr t e' O' n

def S4TblOk : Prop :=
  ∀ (t : 𝔸) (ot : Option Fml) (u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
    (Ls : List (RdL M sem E G F c τ Jr))
    (r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q),
    S4Fr M sem E own G F Jr J c τ sd t ot u Ls r →
    ∀ p ∈ Ls, p.2.r.2.1.toTbl = r.2.1.toTbl

def S4SafeOk : Prop :=
  S4Hyp M sem E own G Rs F Jr J J' sd c c' τ →
  ∀ (t : 𝔸) (ot : Option Fml) (u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
    (Ls : List (RdL M sem E G F c τ Jr))
    (r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q),
    S4Fr M sem E own G F Jr J c τ sd t ot u Ls r →
    ∀ p ∈ Ls, SafeActs M p.2.l.2.1

def RdOpqHyp (e : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
    (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × LibSt 𝔸 S W Fml Y E.Q)) : Prop :=
  e.2.2.1.toTbl = Tbl.nil ∧
  BigJoin (e.2.2.1.part ((Env.liberal M sem E F).part e.2.2.2.2)) e.2.2.1.slots e.2.2.2.1 ∧
  Disjoint e.2.2.1.pool.dom e.2.2.1.out.dom ∧
  e.2.2.2.1.2.2.2.dom ⊆ e.1 ∧
  ∀ a ∈ e.2.1.out.dom, e.2.2.1.tok.val a = none

def S4RdOpqOk : Prop :=
  ∀ (t : 𝔸) (ot : Option Fml) (u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
    (Ls : List (RdL M sem E G F c τ Jr))
    (r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q),
    S4Fr M sem E own G F Jr J c τ sd t ot u Ls r →
    ∀ p ∈ Ls, RdOpqHyp sem M E F p.1.2

def S4TokOk : Prop :=
  ∀ (t : 𝔸) (ot : Option Fml) (u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
    (Ls : List (RdL M sem E G F c τ Jr))
    (r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q),
    S4Fr M sem E own G F Jr J c τ sd t ot u Ls r →
    StopOk sem (fun _ => (∅ : Set (Part 𝔸 W Fml))) ot

def S4DGrowOk : Prop :=
  ∀ (t : 𝔸) (ot : Option Fml) (u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
    (Ls : List (RdL M sem E G F c τ Jr))
    (r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q),
    S4Fr M sem E own G F Jr J c τ sd t ot u Ls r →
    ∀ p ∈ Ls, p.1.1.D ⊆ u.1 ∧ p.2.r.1 ⊆ u.1

def S4RestOutOk : Prop :=
  ∀ (t : 𝔸) (ot : Option Fml) (u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
    (Ls : List (RdL M sem E G F c τ Jr))
    (r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q),
    S4Fr M sem E own G F Jr J c τ sd t ot u Ls r → r.2.2.1.out = FMap.empty →
    ∀ p ∈ Ls, p.1.2.2.2.1.out = FMap.empty

def S4RdJrOk : Prop :=
  S4Hyp M sem E own G Rs F Jr J J' sd c c' τ →
  ∀ (t : 𝔸) (ot : Option Fml) (u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
    (Ls : List (RdL M sem E G F c τ Jr))
    (r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q),
    S4Fr M sem E own G F Jr J c τ sd t ot u Ls r →
    ∀ p ∈ Ls, ∀ (s : 𝔸) (z : Y ⊕ A) (g : Part 𝔸 W Fml),
      p.1.2.2.1.out.val s = some (z, g) → s = t ∧ Jr z g

def S4RdNoStopOk : Prop :=
  S4Hyp M sem E own G Rs F Jr J J' sd c c' τ →
  ∀ (t : 𝔸) (ot : Option Fml) (u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
    (Ls : List (RdL M sem E G F c τ Jr))
    (r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q),
    S4Fr M sem E own G F Jr J c τ sd t ot u Ls r →
    ∀ p ∈ Ls, ∀ (κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R Y)
      (p₀ : Part 𝔸 W Fml),
      p.2.r.2.2.1.pool.val t ≠ some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p₀)

def FrLinkStOk : Prop :=
  S4Hyp M sem E own G Rs F Jr J J' sd c c' τ →
  ∀ (t s : 𝔸) (e e' : Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q))
    (O : OLRd M sem E G F c τ Jr)
    (r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q),
    OLOk M sem own G F c τ Jr t e O → e'.1 = e.1 →
    (sys M sem (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c))).step
      O.r r' →
    (∃ (B N : Finset 𝔸) (z : Part 𝔸 W Fml),
      FitsAt sem O.r.2.1 O.r.2.2.2.1 z ∧ Step M sem O.r.2.1 O.r.2.2.2.1 s B N r'.2.1 ∧
      Disjoint B (O.r.1 ∪ supp (𝔸 := 𝔸) z.1) ∧ r'.1 = O.r.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1 ∧
      r'.2.2 = O.r.2.2) →
    OpaqueRd M sem F c e'.2 r' →
    NoExp sem O.l.2.1
      ((Env.liberal M sem (Env.roundEnv M sem E F) (roundF M sem E F)).part O.x.env) O.pre O.x →
    SafeActs M O.l.2.1 → (O.r.2.2.1.pool ≠ FMap.empty → r'.2.1.out = FMap.empty) →
    ∃ O' : OLRd M sem E G F c τ Jr, O'.r = r' ∧ OLSt own s O O' ∧
      OLOk M sem own G F c τ Jr t e' O'

def FrBeginOk : Prop :=
  S4Hyp M sem E own G Rs F Jr J J' sd c c' τ →
  ∀ (t : 𝔸) (ot : Option Fml) (u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
    (Ls : List (RdL M sem E G F c τ Jr))
    (r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q),
    S4Fr M sem E own G F Jr J c τ sd t ot u Ls r →
    StopOk sem (fun _ => (∅ : Set (Part 𝔸 W Fml))) ot →
    ∀ p ∈ Ls, ∀ (x' : A) (p' : Part 𝔸 W Fml),
      p.1.2.2.1.pool.val t = some (Tree.ret (Sum.inr x'), p') →
      ∃ pn : RdL M sem E G F c τ Jr,
        Rounds M sem (Env.liberal M sem E F) c (fun q => F q.env)
          (fun D => sumPost Set.univ (J D)) (fun _ => ∅) t ot G u
          (Ls.map Prod.fst ++ [pn.1]) ∧
        pn.1.1.x = x' ∧ pn.1.1.p = p' ∧ pn.1.1.D = u.1 ∧ pn.1.1.o = p.1.2.2.1.tok.val t ∧
        pn.1.2 = (pn.1.1.D, Cfg.one pn.1.1.T t (c pn.1.1.x) pn.1.1.p pn.1.1.o, pn.1.1.rest) ∧
        OLStartAt t pn.1.1 pn.2 ∧ OLOk M sem own G F c τ Jr t pn.1 pn.2

end

end SSA.V7f394f5c.SC.Pool
